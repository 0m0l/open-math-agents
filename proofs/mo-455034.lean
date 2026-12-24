import OMAStatements.S_mo_455034

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OMA.P_mo_455034

open OMA.S_mo_455034

/-! ## Part 1: Unit Ball `B5 ⊂ ℝ⁵`, `IsBoundedCmDomain`, du Bois-Reymond & `H₀¹(B5)` -/

/-- The open unit ball in `ℝ⁵`. -/
def B5 : Set (EN 5) := Metric.ball (0 : EN 5) 1

/-- Restricted Lebesgue measure on `B5`. -/
noncomputable abbrev μB : Measure (EN 5) := volume.restrict B5

/-- Shortcut for `L²(B5, ℝ)`. -/
abbrev L2B : Type := L2Domain B5

lemma B5_isOpen : IsOpen B5 := Metric.isOpen_ball

lemma B5_measurable : MeasurableSet B5 := B5_isOpen.measurableSet

lemma B5_vol_lt_top : volume B5 < ⊤ := MeasureTheory.measure_ball_lt_top

instance isFiniteMeasure_μB : IsFiniteMeasure μB := ⟨by simp [μB, B5_vol_lt_top]⟩

lemma isBoundedCmDomain_B5 : IsBoundedCmDomain 5 2 B5 := by
  refine ⟨B5_isOpen, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    (convex_ball (0 : EN 5) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    Metric.isBounded_ball, ?_⟩
  intro x₀ hx₀
  have hcd : ContDiff ℝ (2 : ℕ∞) (fun x : EN 5 => ‖x‖ ^ 2 - 1) := by
    have hsq : ContDiff ℝ (2 : ℕ∞) (fun x : EN 5 => ‖x‖ ^ 2) := by
      have : (fun x : EN 5 => ‖x‖ ^ 2) = fun x => @inner ℝ (EN 5) _ x x :=
        funext fun x => (real_inner_self_eq_norm_sq x).symm
      rw [this]
      exact contDiff_id.inner ℝ contDiff_id
    exact hsq.sub contDiff_const
  refine ⟨Set.univ, fun x => ‖x‖ ^ 2 - 1, isOpen_univ, trivial, hcd, ?_, ?_⟩
  · have hx₀_norm : ‖x₀‖ = 1 := by
      have hcl : x₀ ∈ closure B5 := hx₀.1
      have hnot : x₀ ∉ interior B5 := hx₀.2
      rw [B5_isOpen.interior_eq] at hnot
      have hle : ‖x₀‖ ≤ 1 := by
        have hsub : closure B5 ⊆ Metric.closedBall (0 : EN 5) 1 :=
          closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub hcl
      have hge : 1 ≤ ‖x₀‖ := by
        simpa [B5, Metric.mem_ball, dist_zero_right, not_lt] using hnot
      exact le_antisymm hle hge
    have hline : HasDerivAt (fun t : ℝ => x₀ + t • x₀) x₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x₀).const_add x₀
    have hfd0 : HasFDerivAt (fun x : EN 5 => ‖x‖ ^ 2 - 1)
        (fderiv ℝ (fun x : EN 5 => ‖x‖ ^ 2 - 1) x₀) (x₀ + (0 : ℝ) • x₀) := by
      simpa using (hcd.differentiable (by norm_num) x₀).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => ‖x₀ + t • x₀‖ ^ 2 - 1)
        (fderiv ℝ (fun x : EN 5 => ‖x‖ ^ 2 - 1) x₀ x₀) 0 := by
      have h := hfd0.comp_hasDerivAt 0 hline
      exact h
    have h2 : HasDerivAt (fun t : ℝ => ‖x₀ + t • x₀‖ ^ 2 - 1) 2 0 := by
      have heq : (fun t : ℝ => ‖x₀ + t • x₀‖ ^ 2 - 1) = fun t => (1 + t) ^ 2 - 1 := by
        ext t
        rw [show x₀ + t • x₀ = (1 + t) • x₀ by rw [add_smul, one_smul], norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, hx₀_norm, one_pow, mul_one]
      rw [heq]
      have hd : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) (2 * (1 + 0) ^ 1 * 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
      simpa using hd
    intro h0
    have hev := h1.unique h2
    rw [h0] at hev
    norm_num at hev
  · intro x _
    simp only [B5, Metric.mem_ball, dist_zero_right, sub_neg]
    constructor
    · intro hx; nlinarith [norm_nonneg x]
    · intro hx; nlinarith [norm_nonneg x]

/-! ### Measure-preserving coordinate equivalences & 5D Fubini / IBP -/

private noncomputable def toPi5 : EN 5 ≃ᵐ (Fin 5 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm

private lemma mp_toPi5 : MeasurePreserving toPi5 volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)

private noncomputable def split5 (i : Fin 5) : EN 5 ≃ᵐ ℝ × (Fin 4 → ℝ) :=
  toPi5.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) i)

private lemma mp_split5 (i : Fin 5) : MeasurePreserving (split5 i) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) i).comp mp_toPi5

private lemma split5_symm_apply (i : Fin 5) (t : ℝ) (y : Fin 4 → ℝ) :
    (split5 i).symm (t, y) = WithLp.toLp 2 (Fin.insertNth i t y) := rfl

private lemma split5_symm_coord (i : Fin 5) (t : ℝ) (y : Fin 4 → ℝ) :
    ((split5 i).symm (t, y)) i = t := by
  simp [split5_symm_apply]

private lemma split5_symm_eq_add_smul (i : Fin 5) (t : ℝ) (y : Fin 4 → ℝ) :
    (split5 i).symm (t, y) = (split5 i).symm (0, y) + t • EuclideanSpace.single i 1 := by
  ext j
  simp only [split5_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private lemma hasDerivAt_split5_symm (i : Fin 5) (t : ℝ) (y : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => (split5 i).symm (s, y)) (EuclideanSpace.single i 1) t := by
  have h : (fun s : ℝ => (split5 i).symm (s, y)) =
      fun s => (split5 i).symm (0, y) + s • EuclideanSpace.single i 1 :=
    funext fun s => split5_symm_eq_add_smul i s y
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    ((split5 i).symm (0, y))

private lemma abs_coord_le_norm {N : ℕ} (x : EN N) (i : Fin N) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Partial derivative along `j`-th coordinate on `EN 5`. -/
noncomputable def pderiv (j : Fin 5) (φ : EN 5 → ℝ) (x : EN 5) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

lemma contDiff_pderiv {φ : EN 5 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (pderiv j φ) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := by
    rw [contDiff_infty]; intro n
    exact (contDiff_infty.mp hφ (n + 1)).fderiv_right le_rfl
  exact hf.clm_apply contDiff_const

lemma hasCompactSupport_pderiv {φ : EN 5 → ℝ} (hcs : HasCompactSupport φ) (j : Fin 5) :
    HasCompactSupport (pderiv j φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro x hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ φ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  exact hx (by simp [pderiv, hfd])

lemma tsupport_pderiv_subset {φ : EN 5 → ℝ} (j : Fin 5) :
    tsupport (pderiv j φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ φ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  exact hx (by simp [pderiv, hfd])

lemma isTestFunOn_pderiv {O : Set (EN 5)} {φ : EN 5 → ℝ} (hφ : IsTestFunOn O φ) (j : Fin 5) :
    IsTestFunOn O (pderiv j φ) :=
  ⟨contDiff_pderiv hφ.1 j, hasCompactSupport_pderiv hφ.2.1 j,
    (tsupport_pderiv_subset j).trans hφ.2.2⟩

/-- Integration by parts on `ℝ⁵` for `u` differentiable along coordinate `j` on `tsupport φ`
with continuous `u, du` on `tsupport φ`. -/
lemma ibp_compact {u du φ : EN 5 → ℝ} (j : Fin 5)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hu_cont : ContinuousOn u (tsupport φ)) (hdu_cont : ContinuousOn du (tsupport φ))
    (hu_deriv : ∀ x ∈ tsupport φ,
      HasDerivAt (fun s : ℝ => u (x + s • EuclideanSpace.single j 1)) (du x) 0) :
    ∫ x : EN 5, du x * φ x = - ∫ x : EN 5, u x * pderiv j φ x := by
  let G : EN 5 → ℝ := fun x => u x * φ x
  let H : EN 5 → ℝ := fun x => du x * φ x + u x * pderiv j φ x
  have hsupp_G : Function.support G ⊆ tsupport φ := fun x hx =>
    subset_tsupport φ fun h0 => hx (by simp [G, h0])
  have hsupp_H : Function.support H ⊆ tsupport φ := fun x hx => by
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hφ0 : φ x = 0 := hzero.eq_of_nhds
    have hfd0 : fderiv ℝ φ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [H, pderiv, hφ0, hfd0])
  have hcont_mul : ∀ {f ψ : EN 5 → ℝ}, ContinuousOn f (tsupport φ) → Continuous ψ →
      Function.support ψ ⊆ tsupport φ → Continuous (fun x => f x * ψ x) := by
    intro f ψ hf hψ hsub
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · by_cases hψ0 : ψ x = 0
      · obtain ⟨M, hM⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hf
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hM1 : 0 < max M 0 + 1 := by positivity
        obtain ⟨δ, hδ, hψδ⟩ := Metric.continuousAt_iff.mp hψ.continuousAt (ε / (max M 0 + 1)) (div_pos hε hM1)
        refine ⟨δ, hδ, fun y hy => ?_⟩
        rw [Real.dist_eq, hψ0, mul_zero, sub_zero, abs_mul]
        by_cases hy_mem : y ∈ tsupport φ
        · have hfy : |f y| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM y hy_mem).trans (le_max_left _ _)
          have hψy : |ψ y| < ε / (max M 0 + 1) := by
            have := hψδ hy; rwa [Real.dist_eq, hψ0, sub_zero] at this
          calc |f y| * |ψ y| ≤ max M 0 * |ψ y| := mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
            _ ≤ (max M 0 + 1) * |ψ y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := mul_lt_mul_of_pos_left hψy hM1
            _ = ε := mul_div_cancel₀ ε hM1.ne'
        · have hψy0 : ψ y = 0 := by by_contra hne; exact hy_mem (hsub hne)
          rw [hψy0, abs_zero, mul_zero]; exact hε
      · have hopen : IsOpen {y | ψ y ≠ 0} := isOpen_ne.preimage hψ
        have hx_int : x ∈ interior (tsupport φ) := mem_interior.mpr ⟨{y | ψ y ≠ 0}, hsub, hopen, hψ0⟩
        exact (hf.continuousAt (mem_interior_iff_mem_nhds.mp hx_int)).mul hψ.continuousAt
    · have hU : (tsupport φ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
      have hev : (fun y => f y * ψ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU] with y hy
        have hψy : ψ y = 0 := by by_contra hne; exact hy (hsub hne)
        simp [hψy]
      exact continuousAt_const.congr hev.symm
  have h1_cont : Continuous (fun x => du x * φ x) :=
    hcont_mul hdu_cont hφ_cd.continuous (subset_tsupport φ)
  have h2_cont : Continuous (fun x => u x * pderiv j φ x) :=
    hcont_mul hu_cont (contDiff_pderiv hφ_cd j).continuous
      ((subset_tsupport _).trans (tsupport_pderiv_subset j))
  have h1_int : Integrable (fun x => du x * φ x) volume :=
    h1_cont.integrable_of_hasCompactSupport hφ_cs.mul_left
  have h2_int : Integrable (fun x => u x * pderiv j φ x) volume :=
    h2_cont.integrable_of_hasCompactSupport (hasCompactSupport_pderiv hφ_cs j).mul_left
  have hH_int : Integrable H volume := h1_int.add h2_int
  obtain ⟨M, hM⟩ := hφ_cs.isBounded.subset_ball (0 : EN 5)
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hzero_out : ∀ x : EN 5, R ≤ ‖x‖ → x ∉ tsupport φ := by
    intro x hx hmem
    have hb : x ∈ Metric.ball (0 : EN 5) M := hM hmem
    rw [Metric.mem_ball, dist_zero_right] at hb
    linarith [le_max_left M 1]
  have hH_zero : ∫ x : EN 5, H x = 0 := by
    rw [← (mp_split5 j).symm.integral_comp (split5 j).symm.measurableEmbedding H]
    have hcomp_int : Integrable (fun p : ℝ × (Fin 4 → ℝ) => H ((split5 j).symm p)) volume :=
      ((mp_split5 j).symm.integrable_comp_emb (split5 j).symm.measurableEmbedding).mpr hH_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hsupp_t : ∀ t : ℝ, t ∉ Set.Ioc (-R) R → H ((split5 j).symm (t, y)) = 0 := by
      intro t ht
      by_contra hne
      have hmem := hsupp_H hne
      have hcoord := abs_coord_le_norm ((split5 j).symm (t, y)) j
      rw [split5_symm_coord] at hcoord
      have hge : R ≤ |t| := by
        by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact ht ⟨hlt.1, hlt.2.le⟩
      exact hzero_out _ (hge.trans hcoord) hmem
    have heq_int : ∫ t : ℝ, H ((split5 j).symm (t, y)) =
        ∫ t in (-R)..R, H ((split5 j).symm (t, y)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_t).symm
    change ∫ t : ℝ, H ((split5 j).symm (t, y)) = 0
    rw [heq_int]
    have hderiv_G : ∀ t : ℝ,
        HasDerivAt (fun s => G ((split5 j).symm (s, y))) (H ((split5 j).symm (t, y))) t := by
      intro t
      let x := (split5 j).symm (t, y)
      by_cases hx : x ∈ tsupport φ
      · have hφ_d : HasDerivAt (fun s => φ ((split5 j).symm (s, y))) (pderiv j φ x) t :=
          (hφ_cd.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_split5_symm j t y)
        have hu_d : HasDerivAt (fun s => u ((split5 j).symm (s, y))) (du x) t := by
          have hshift : (fun s => u ((split5 j).symm (s, y))) =
              fun s => u (x + (s - t) • EuclideanSpace.single j 1) := by
            ext s; congr 1
            rw [split5_symm_eq_add_smul j s y, show x = (split5 j).symm (0, y) + t • EuclideanSpace.single j 1 from
              split5_symm_eq_add_smul j t y, add_assoc, ← add_smul]; ring_nf
          rw [hshift]
          have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
          have hc := HasDerivAt.comp (h₂ := fun s => u (x + s • EuclideanSpace.single j 1))
            (h := fun s : ℝ => s - t) t (by rw [sub_self]; exact hu_deriv x hx) hsub
          exact hc.congr_deriv (mul_one _)
        exact hu_d.mul hφ_d
      · have hopen : (tsupport φ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
        have hcont_l : Continuous (fun s : ℝ => (split5 j).symm (s, y)) := by
          have : (fun s : ℝ => (split5 j).symm (s, y)) =
              fun s => (split5 j).symm (0, y) + s • EuclideanSpace.single j 1 :=
            funext fun s => split5_symm_eq_add_smul j s y
          rw [this]; fun_prop
        have hnhds : {s | (split5 j).symm (s, y) ∉ tsupport φ} ∈ 𝓝 t :=
          hcont_l.continuousAt.preimage_mem_nhds hopen
        have hevG : (fun s => G ((split5 j).symm (s, y))) =ᶠ[𝓝 t] 0 := by
          filter_upwards [hnhds] with s hs
          by_contra hne; exact hs (hsupp_G hne)
        have hHx0 : H x = 0 := by by_contra hne; exact hx (hsupp_H hne)
        rw [hHx0]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hevG
    have hH_cont_t : Continuous (fun s : ℝ => H ((split5 j).symm (s, y))) := by
      have hcont_l : Continuous (fun s : ℝ => (split5 j).symm (s, y)) := by
        have : (fun s : ℝ => (split5 j).symm (s, y)) =
            fun s => (split5 j).symm (0, y) + s • EuclideanSpace.single j 1 :=
          funext fun s => split5_symm_eq_add_smul j s y
        rw [this]; fun_prop
      exact (h1_cont.add h2_cont).comp hcont_l
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_G t)
      (hH_cont_t.intervalIntegrable (-R) R)]
    have hGR : G ((split5 j).symm (R, y)) = 0 := by
      by_contra hne
      have hcoord := abs_coord_le_norm ((split5 j).symm (R, y)) j
      rw [split5_symm_coord, abs_of_pos hR_pos] at hcoord
      exact hzero_out _ hcoord (hsupp_G hne)
    have hGmR : G ((split5 j).symm (-R, y)) = 0 := by
      by_contra hne
      have hcoord := abs_coord_le_norm ((split5 j).symm (-R, y)) j
      rw [split5_symm_coord, abs_neg, abs_of_pos hR_pos] at hcoord
      exact hzero_out _ hcoord (hsupp_G hne)
    rw [hGR, hGmR, sub_self]
  have hadd : (∫ x : EN 5, du x * φ x) + (∫ x : EN 5, u x * pderiv j φ x) = 0 := by
    rw [← integral_add h1_int h2_int]; exact hH_zero
  linarith

/-! ### 5D du Bois-Reymond Lemma on Open Boxes and on `B5` -/

private lemma ae_eq_zero_of_forall_rat_Ioc_1d {f : ℝ → ℝ} (hf : Integrable f volume)
    (h0 : ∀ p q : ℚ, ∫ x in Set.Ioc (p : ℝ) (q : ℝ), f x = 0) :
    f =ᵐ[volume] 0 := by
  have hIoc : ∀ a b : ℝ, ∫ x in Set.Ioc a b, f x = 0 := by
    intro a b
    by_cases hab : a < b
    · have hex_p : ∀ n : ℕ, ∃ p : ℚ, a < (p : ℝ) ∧ (p : ℝ) < a + (b - a) / ((n : ℝ) + 3) := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      have hex_q : ∀ n : ℕ, ∃ q : ℚ, b - (b - a) / ((n : ℝ) + 3) < (q : ℝ) ∧ (q : ℝ) < b := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      choose p hp1 hp2 using hex_p
      choose q hq1 hq2 using hex_q
      have hlim : Tendsto (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x)
          atTop (𝓝 (∫ x : ℝ, (Set.Ioo a b).indicator f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
          (fun n => ae_of_all _ fun x => by
            by_cases hx : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ)
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx])
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx]
          have hgap : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
          obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / min (x - a) (b - x))
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
          have hδ : (b - a) / ((n : ℝ) + 3) < min (x - a) (b - x) := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have h1 := (div_lt_iff₀ hgap).mp hM
            have h2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          have hx' : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ) :=
            ⟨by linarith [hp2 n, lt_min_iff.mp hδ], by linarith [hq1 n, lt_min_iff.mp hδ]⟩
          rw [Set.indicator_of_mem hx']
        · rw [Set.indicator_of_notMem hx]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hnot : x ∉ Set.Ioc (p n : ℝ) (q n : ℝ) := fun hmem =>
            hx ⟨lt_trans (hp1 n) hmem.1, lt_of_le_of_lt hmem.2 (hq2 n)⟩
          rw [Set.indicator_of_notMem hnot]
      have hzero : (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x) = fun _ => 0 := by
        ext n; rw [integral_indicator measurableSet_Ioc]; exact h0 (p n) (q n)
      rw [hzero] at hlim
      have heq := tendsto_nhds_unique hlim tendsto_const_nhds
      rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      exact heq
    · rw [Set.Ioc_eq_empty hab, setIntegral_empty]
  let g : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g volume := hf.congr hg_ae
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
    have hg0 : ∫ x in Set.Ioc a b, g x = 0 := by
      rw [← setIntegral_congr_ae measurableSet_Ioc (hg_ae.mono fun x hx _ => hx)]
      exact hIoc a b
    have hdiff : (∫ x in Set.Ioc a b, gp x) - (∫ x in Set.Ioc a b, gm x) = 0 := by
      rw [← integral_sub hgp_int.integrableOn hgm_int.integrableOn]
      simpa [hsub] using hg0
    linarith
  have hg_nonpos : ∀ᵐ x ∂volume, g x ≤ 0 := by
    let S : Set ℝ := {x : ℝ | 0 < g x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg_meas
    have hν2_zero : ν₂ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gm] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν1_zero : ∫⁻ x in S, ENNReal.ofReal (gp x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₁ S = 0; rw [hν_eq, hν2_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgp_meas)).mp hν1_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hgt; push Not at hgt
    have h1 := hx hgt; dsimp [gp] at h1
    rw [max_eq_left hgt.le, ENNReal.ofReal_eq_zero] at h1; linarith
  have hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x := by
    let S : Set ℝ := {x : ℝ | g x < 0}
    have hS : MeasurableSet S := measurableSet_lt hg_meas measurable_const
    have hν1_zero : ν₁ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gp] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν2_zero : ∫⁻ x in S, ENNReal.ofReal (gm x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₂ S = 0; rw [← hν_eq, hν1_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgm_meas)).mp hν2_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hlt; push Not at hlt
    have h1 := hx hlt; dsimp [gm] at h1
    rw [max_eq_left (by linarith), ENNReal.ofReal_eq_zero] at h1; linarith
  exact hg_ae.trans (by filter_upwards [hg_nonpos, hg_nonneg] with x h1 h2; exact le_antisymm h1 h2)

private lemma ae_eq_zero_of_forall_rat_box_pi :
    ∀ {N : ℕ} {f : (Fin N → ℝ) → ℝ}, Integrable f volume →
      (∀ p q : Fin N → ℚ, ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f x = 0) →
      f =ᵐ[volume] 0
  | 0, f, _, h0 => by
    have h1 := h0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have huniv : Set.univ.pi (fun j : Fin 0 => Set.Ioc ((Fin.elim0 j : ℚ) : ℝ) ((Fin.elim0 j : ℚ) : ℝ)) = Set.univ := by
      ext x; simp
    rw [huniv, Measure.restrict_univ] at h1
    have hval : (∫ x : Fin 0 → ℝ, f x) = f (fun j => Fin.elim0 j) := by
      have huniq : (fun x : Fin 0 → ℝ => f x) = fun _ => f (fun j => Fin.elim0 j) := by
        ext x; congr 1; ext j; exact Fin.elim0 j
      rw [huniq, integral_const]
      have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by simp [Measure.real, volume]
      rw [hvol, smul_eq_mul, one_mul]
    rw [hval] at h1
    exact ae_of_all _ fun x => by
      have hx : x = fun j => Fin.elim0 j := by ext j; exact Fin.elim0 j
      rw [hx]; exact h1
  | N + 1, f, hf, h0 => by
    let e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    let g : ℝ × (Fin N → ℝ) → ℝ := f ∘ e.symm
    have hg_int : Integrable g (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    have hslice_zero : ∀ p' q' : Fin N → ℚ, ∀ᵐ t ∂volume,
        ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      intro p' q'
      let S' : Set (Fin N → ℝ) := Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ))
      have hS' : MeasurableSet S' := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      let gS : ℝ × (Fin N → ℝ) → ℝ := (Set.univ ×ˢ S').indicator g
      have hgS_int : Integrable gS (volume.prod volume) :=
        hg_int.indicator (MeasurableSet.univ.prod hS')
      have h1d_int : Integrable (fun t : ℝ => ∫ y : Fin N → ℝ, gS (t, y)) volume :=
        hgS_int.integral_prod_left
      have h1d_eq : ∀ t : ℝ, (∫ y : Fin N → ℝ, gS (t, y)) = ∫ y in S', g (t, y) := by
        intro t
        have : (fun y => gS (t, y)) = S'.indicator (fun y => g (t, y)) := by
          ext y; by_cases hy : y ∈ S' <;> simp [gS, hy]
        rw [this, integral_indicator hS']
      have h1d_zero : ∀ p₀ q₀ : ℚ, ∫ t in Set.Ioc (p₀ : ℝ) (q₀ : ℝ), (∫ y : Fin N → ℝ, gS (t, y)) = 0 := by
        intro p₀ q₀
        let I₀ : Set ℝ := Set.Ioc (p₀ : ℝ) (q₀ : ℝ)
        have hI₀ : MeasurableSet I₀ := measurableSet_Ioc
        let p : Fin (N + 1) → ℚ := Fin.cons p₀ p'
        let q : Fin (N + 1) → ℚ := Fin.cons q₀ q'
        let B : Set (Fin (N + 1) → ℝ) := Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ))
        have hpre : e.symm ⁻¹' B = I₀ ×ˢ S' := by
          ext ⟨t, y⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, B, I₀, S', p, q]
          constructor
          · intro h; refine ⟨by simpa [e] using h 0, fun j => by simpa [e] using h j.succ⟩
          · rintro ⟨ht, hy⟩ j; refine Fin.cases ?_ ?_ j
            · simpa [e] using ht
            · intro i; simpa [e] using hy i
        have hind : (∫ t in I₀, ∫ y : Fin N → ℝ, gS (t, y)) = ∫ z in I₀ ×ˢ S', g z ∂(volume.prod volume) := by
          have h1 : (∫ t in I₀, ∫ y : Fin N → ℝ, gS (t, y)) =
              ∫ t : ℝ, ∫ y : Fin N → ℝ, (I₀ ×ˢ S').indicator g (t, y) := by
            rw [← integral_indicator hI₀]
            congr 1; ext t
            by_cases ht : t ∈ I₀
            · rw [Set.indicator_of_mem ht]
              congr 1; ext y; by_cases hy : y ∈ S' <;> simp [gS, ht, hy]
            · rw [Set.indicator_of_notMem ht]; symm
              have : (fun y => (I₀ ×ˢ S').indicator g (t, y)) = fun _ => 0 := by ext y; simp [ht]
              rw [this, integral_zero]
          rw [h1, ← integral_prod _ (hg_int.indicator (hI₀.prod hS')), integral_indicator (hI₀.prod hS')]
        rw [hind, ← hpre]
        have hset_eq : (∫ z in e.symm ⁻¹' B, g z ∂(volume.prod volume)) = ∫ x in B, f x :=
          hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding f B
        rw [hset_eq]; exact h0 p q
      filter_upwards [ae_eq_zero_of_forall_rat_Ioc_1d h1d_int h1d_zero] with t ht
      rw [← h1d_eq t]; exact ht
    have hall : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume ∧
        ∀ p' q' : Fin N → ℚ, ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      have h1 : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume := hg_int.prod_right_ae
      have h2 : ∀ᵐ t ∂volume, ∀ p' q' : Fin N → ℚ,
          ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
        rw [ae_all_iff]; intro p'; rw [ae_all_iff]; intro q'; exact hslice_zero p' q'
      filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
    have hae_ae : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = 0 :=
      hall.mono fun t ⟨hint, hbox⟩ => ae_eq_zero_of_forall_rat_box_pi hint hbox
    let g' : ℝ × (Fin N → ℝ) → ℝ := hg_int.aestronglyMeasurable.mk g
    have hg'_meas : Measurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg'_ae : g =ᵐ[volume.prod volume] g' := hg_int.aestronglyMeasurable.ae_eq_mk
    have hg'_zero : g' =ᵐ[volume.prod volume] 0 := by
      have hS : MeasurableSet {z : ℝ × (Fin N → ℝ) | g' z ≠ 0} :=
        (measurableSet_eq_fun hg'_meas measurable_const).compl
      have hae_eq_slice : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = g' (t, y) :=
        Measure.ae_ae_of_ae_prod hg'_ae
      have hzero_slice : ∀ᵐ t ∂volume, volume {y : Fin N → ℝ | g' (t, y) ≠ 0} = 0 := by
        filter_upwards [hae_ae, hae_eq_slice] with t ht1 ht2
        rw [ae_iff] at ht1 ht2
        have hsub : {y | g' (t, y) ≠ 0} ⊆ {y | ¬ g (t, y) = 0} ∪ {y | ¬ g (t, y) = g' (t, y)} := by
          intro y hy; by_cases h : g (t, y) = g' (t, y)
          · left; intro h0; exact hy (h.symm.trans h0)
          · right; exact h
        exact measure_mono_null hsub (measure_union_null ht1 ht2)
      rw [Filter.EventuallyEq, ae_iff]
      change (volume.prod volume) {z : ℝ × (Fin N → ℝ) | g' z ≠ 0} = 0
      rw [Measure.prod_apply hS]
      have hpre_eq : ∀ t : ℝ, Prod.mk t ⁻¹' {z : ℝ × (Fin N → ℝ) | g' z ≠ 0} = {y | g' (t, y) ≠ 0} :=
        fun _ => rfl
      simp_rw [hpre_eq]
      rw [lintegral_congr_ae hzero_slice, lintegral_zero]
    have hg_zero : g =ᵐ[volume.prod volume] 0 := hg'_ae.trans hg'_zero
    have hf_zero : (g ∘ e) =ᵐ[volume] ((fun _ : ℝ × (Fin N → ℝ) => (0 : ℝ)) ∘ e) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hg_zero
    refine hf_zero.mono fun x hx => ?_
    simpa [g] using hx

/-- Open box in `EN 5`. -/
def boxEN (A B : Fin 5 → ℝ) : Set (EN 5) :=
  {x : EN 5 | ∀ j : Fin 5, x j ∈ Set.Ioo (A j) (B j)}

lemma boxEN_isOpen (A B : Fin 5 → ℝ) : IsOpen (boxEN A B) := by
  have heq : boxEN A B = ⋂ j : Fin 5, (fun x : EN 5 => x j) ⁻¹' Set.Ioo (A j) (B j) := by
    ext x; simp [boxEN]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous

lemma boxEN_measurable (A B : Fin 5 → ℝ) : MeasurableSet (boxEN A B) :=
  (boxEN_isOpen A B).measurableSet

lemma boxEN_preimage (A B : Fin 5 → ℝ) :
    toPi5 ⁻¹' (Set.univ.pi fun j : Fin 5 => Set.Ioo (A j) (B j)) = boxEN A B := by
  ext x; simp [boxEN, toPi5]

private lemma contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Product of 1D smooth compactly supported bumps approximating `boxEN a b`. -/
lemma boxEN_prod_bump (a b : Fin 5 → ℝ) (hab : ∀ j : Fin 5, a j < b j) (n : ℕ) :
    ∃ ψ : Fin 5 → ℝ → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ Set.Ioo (a j) (b j)) ∧
      (∀ x : EN 5, 0 ≤ (∏ j : Fin 5, ψ j (x j)) ∧ (∏ j : Fin 5, ψ j (x j)) ≤ 1) ∧
      (∀ x : EN 5, (∀ j : Fin 5, |x j - (a j + b j) / 2| ≤ ((b j - a j) / 2) * (1 - 2 / ((n : ℝ) + 4))) →
        (∏ j : Fin 5, ψ j (x j)) = 1) ∧
      (∀ x : EN 5, x ∉ boxEN a b → (∏ j : Fin 5, ψ j (x j)) = 0) := by
  let c : Fin 5 → ℝ := fun j => (a j + b j) / 2
  let r : Fin 5 → ℝ := fun j => (b j - a j) / 2
  have hr : ∀ j, 0 < r j := fun j => by dsimp [r]; linarith [hab j]
  let bump : ∀ j : Fin 5, ContDiffBump (c j) := fun j =>
    ⟨r j * (1 - 2 / ((n : ℝ) + 4)), r j * (1 - 1 / ((n : ℝ) + 4)),
      mul_pos (hr j) (by
        have h1 : (2 : ℝ) / ((n : ℝ) + 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith),
      mul_lt_mul_of_pos_left (by
        have h1 : (1 : ℝ) / ((n : ℝ) + 4) < 2 / ((n : ℝ) + 4) := by
          apply div_lt_div_of_pos_right (by norm_num) (by positivity)
        linarith) (hr j)⟩
  refine ⟨fun j t => bump j t, fun j => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨(bump j).contDiff, (bump j).hasCompactSupport, ?_⟩
    rw [(bump j).tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    have hpos : (0 : ℝ) < r j * (1 / ((n : ℝ) + 4)) := mul_pos (hr j) (by positivity)
    have hlt : r j * (1 - 1 / ((n : ℝ) + 4)) < r j := by nlinarith
    dsimp only [bump, c, r] at ht hlt
    exact ⟨by linarith, by linarith⟩
  · exact ⟨Finset.prod_nonneg fun j _ => (bump j).nonneg,
      Finset.prod_le_one (fun j _ => (bump j).nonneg) (fun j _ => (bump j).le_one)⟩
  · refine Finset.prod_eq_one fun j _ => (bump j).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hx j
  · simp only [boxEN, Set.mem_ofPred_eq, Set.mem_Ioo, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ j) ((bump j).zero_of_le_dist ?_)
    rw [Real.dist_eq]
    have hlt : r j * (1 - 1 / ((n : ℝ) + 4)) < r j := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      nlinarith [hr j]
    by_contra hnot; push Not at hnot
    have habs := abs_lt.mp (lt_trans hnot hlt)
    dsimp only [bump, c, r] at habs
    exact hj ⟨by linarith, by linarith⟩

/-- 5D du Bois-Reymond lemma on an open box `boxEN A B`, using ONLY product test functions! -/
lemma ae_eq_zero_of_forall_prodTest_boxEN (A B : Fin 5 → ℝ) {f : EN 5 → ℝ}
    (hf : IntegrableOn f (boxEN A B) volume)
    (h0 : ∀ ψ : Fin 5 → ℝ → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ Set.Ioo (A j) (B j)) →
      ∫ x in boxEN A B, f x * (∏ j : Fin 5, ψ j (x j)) = 0) :
    ∀ᵐ x ∂(volume.restrict (boxEN A B)), f x = 0 := by
  let U := boxEN A B
  have hU_meas : MeasurableSet U := boxEN_measurable A B
  have hsub_zero : ∀ a b : Fin 5 → ℝ, (∀ j, A j < a j ∧ a j < b j ∧ b j < B j) →
      ∫ x in boxEN a b, f x = 0 := by
    intro a b hab
    let K := boxEN a b
    have hK_meas : MeasurableSet K := boxEN_measurable a b
    have hK_sub : K ⊆ U := fun x hx j =>
      ⟨lt_trans (hab j).1 (hx j).1, lt_trans (hx j).2 (hab j).2.2⟩
    choose ψ hψ_prop hψ_bd hψ_one hψ_zero using fun n => boxEN_prod_bump a b (fun j => (hab j).2.1) n
    have hlim : Tendsto (fun n : ℕ => ∫ x in U, f x * (∏ j : Fin 5, ψ n j (x j)))
        atTop (𝓝 (∫ x in U, K.indicator f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => hf.aestronglyMeasurable.mul
          (continuous_finsetProd _ fun j _ =>
            (hψ_prop n j).1.continuous.comp (EuclideanSpace.proj j).continuous).aestronglyMeasurable)
        hf.norm
        (fun n => ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_of_nonneg (hψ_bd n x).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bd n x).2)
        (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have hgap : ∀ j : Fin 5, 0 < (b j - a j) / 2 - |x j - (a j + b j) / 2| := fun j => by
          have hmem := hx j
          have : |x j - (a j + b j) / 2| < (b j - a j) / 2 := by
            rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
          linarith
        obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin 5,
          (b j - a j) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|))
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
        have h1 : (∏ j : Fin 5, ψ n j (x j)) = 1 := hψ_one n x fun j => by
          have hle : (b j - a j) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (M : ℝ) :=
            lt_of_le_of_lt
              (Finset.single_le_sum (f := fun i : Fin 5 => (b i - a i) / ((b i - a i) / 2 - |x i - (a i + b i) / 2|))
                (fun i _ => div_nonneg (by linarith [(hab i).2.1]) (hgap i).le) (Finset.mem_univ j)) hM
          have hnj : (b j - a j) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (n : ℝ) + 4 := by
            have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hlt : (b j - a j) / ((n : ℝ) + 4) < (b j - a j) / 2 - |x j - (a j + b j) / 2| := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
            have := (div_lt_iff₀ (hgap j)).mp hnj
            linarith
          have h3 : ((b j - a j) / 2) * (1 - 2 / ((n : ℝ) + 4)) =
              (b j - a j) / 2 - (b j - a j) / ((n : ℝ) + 4) := by ring
          linarith
        rw [h1, mul_one]
      · rw [Set.indicator_of_notMem hx]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        rw [hψ_zero n x hx, mul_zero]
    have hzero : (fun n : ℕ => ∫ x in U, f x * (∏ j : Fin 5, ψ n j (x j))) = fun _ => 0 := by
      ext n
      refine h0 (ψ n) fun j => ⟨(hψ_prop n j).1, (hψ_prop n j).2.1,
        (hψ_prop n j).2.2.trans fun t ht => ⟨lt_trans (hab j).1 ht.1, lt_trans ht.2 (hab j).2.2⟩⟩
    rw [hzero] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [integral_indicator hK_meas, Measure.restrict_restrict hK_meas, Set.inter_eq_left.mpr hK_sub] at heq
    exact heq
  let g : (Fin 5 → ℝ) → ℝ := (U.indicator f) ∘ toPi5.symm
  have hg_int : Integrable g volume :=
    (mp_toPi5.symm.integrable_comp_emb toPi5.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff hU_meas).mpr hf)
  have hrat : ∀ p q : Fin 5 → ℚ,
      ∫ y in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), g y = 0 := by
    intro p q
    let a : Fin 5 → ℝ := fun j => max (A j) (p j : ℝ)
    let b : Fin 5 → ℝ := fun j => min (B j) (q j : ℝ)
    by_cases hab : ∀ j : Fin 5, a j < b j
    · let an : ℕ → Fin 5 → ℝ := fun n j => a j + (b j - a j) / ((n : ℝ) + 4)
      let bn : ℕ → Fin 5 → ℝ := fun n j => b j - (b j - a j) / ((n : ℝ) + 4)
      have hδ_pos : ∀ (n : ℕ) (j : Fin 5), 0 < (b j - a j) / ((n : ℝ) + 4) := fun n j =>
        div_pos (sub_pos.mpr (hab j)) (by positivity)
      have han_lt : ∀ (n : ℕ) (j : Fin 5), A j < an n j ∧ an n j < bn n j ∧ bn n j < B j := fun n j => by
        have hpos := hδ_pos n j
        have hdiv : (2 : ℝ) / ((n : ℝ) + 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hlt2 : 2 * ((b j - a j) / ((n : ℝ) + 4)) < b j - a j := by
          have heq : 2 * ((b j - a j) / ((n : ℝ) + 4)) = (2 / ((n : ℝ) + 4)) * (b j - a j) := by ring
          rw [heq]; nlinarith [hab j]
        dsimp [an, bn]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) (by linarith), by linarith,
          lt_of_lt_of_le (by linarith) (min_le_left _ _)⟩
      have hlim : Tendsto (fun n : ℕ => ∫ x : EN 5, (boxEN (an n) (bn n)).indicator f x)
          atTop (𝓝 (∫ x : EN 5, (boxEN a b).indicator f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖U.indicator f x‖)
          (fun n => ((integrable_indicator_iff (boxEN_measurable _ _)).mpr
            (hf.mono_set fun x hx j => ⟨lt_trans (han_lt n j).1 (hx j).1,
              lt_trans (hx j).2 (han_lt n j).2.2⟩)).aestronglyMeasurable)
          ((integrable_indicator_iff hU_meas).mpr hf).norm
          (fun n => ae_of_all _ fun x => by
            by_cases hx : x ∈ boxEN (an n) (bn n)
            · have hxU : x ∈ U := fun j => ⟨lt_trans (han_lt n j).1 (hx j).1,
                lt_trans (hx j).2 (han_lt n j).2.2⟩
              simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxU]
            · simp [Set.indicator_of_notMem hx])
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ boxEN a b
        · rw [Set.indicator_of_mem hx]
          have hgap : ∀ j : Fin 5, 0 < min (x j - a j) (b j - x j) := fun j =>
            lt_min (sub_pos.mpr (hx j).1) (sub_pos.mpr (hx j).2)
          obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin 5, (b j - a j) / min (x j - a j) (b j - x j))
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
          have hmem : x ∈ boxEN (an n) (bn n) := fun j => by
            have hle : (b j - a j) / min (x j - a j) (b j - x j) < (M : ℝ) :=
              lt_of_le_of_lt
                (Finset.single_le_sum (f := fun i : Fin 5 => (b i - a i) / min (x i - a i) (b i - x i))
                  (fun i _ => div_nonneg (sub_pos.mpr (hab i)).le (hgap i).le) (Finset.mem_univ j)) hM
            have hnj : (b j - a j) / min (x j - a j) (b j - x j) < (n : ℝ) + 4 := by
              have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hδ : (b j - a j) / ((n : ℝ) + 4) < min (x j - a j) (b j - x j) := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
              have := (div_lt_iff₀ (hgap j)).mp hnj
              linarith
            exact ⟨by dsimp [an]; linarith [lt_min_iff.mp hδ], by dsimp [bn]; linarith [lt_min_iff.mp hδ]⟩
          rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hx]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hnot : x ∉ boxEN (an n) (bn n) := fun hmem =>
            hx fun j =>
              ⟨lt_trans (by dsimp [an]; linarith [hδ_pos n j]) (hmem j).1,
               lt_trans (hmem j).2 (by dsimp [bn]; linarith [hδ_pos n j])⟩
          rw [Set.indicator_of_notMem hnot]
      have hzero : (fun n : ℕ => ∫ x : EN 5, (boxEN (an n) (bn n)).indicator f x) = fun _ => 0 := by
        ext n; rw [integral_indicator (boxEN_measurable _ _)]; exact hsub_zero (an n) (bn n) (han_lt n)
      rw [hzero] at hlim
      have hab0 : ∫ x in boxEN a b, f x = 0 := by
        rw [← integral_indicator (boxEN_measurable a b)]
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      let S_Ioc : Set (Fin 5 → ℝ) := Set.univ.pi fun j => Set.Ioc (p j : ℝ) (q j : ℝ)
      let S_Ioo : Set (Fin 5 → ℝ) := Set.univ.pi fun j => Set.Ioo (p j : ℝ) (q j : ℝ)
      have hae_set : S_Ioo =ᵐ[volume] S_Ioc := by
        have hdiff : S_Ioc \ S_Ioo ⊆ ⋃ j : Fin 5, {y : Fin 5 → ℝ | y j = (q j : ℝ)} := by
          intro y hy
          simp only [Set.mem_sdiff, S_Ioc, S_Ioo, Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Ioo,
            not_forall] at hy
          obtain ⟨h1, j, hj⟩ := hy
          refine Set.mem_iUnion.mpr ⟨j, ?_⟩
          have hlt := (h1 j).1
          have hle := (h1 j).2
          have hnot : ¬ y j < (q j : ℝ) := fun h => hj ⟨hlt, h⟩
          exact le_antisymm hle (not_lt.mp hnot)
        have hnull : volume (S_Ioc \ S_Ioo) = 0 := by
          refine measure_mono_null hdiff (measure_iUnion_null fun j => ?_)
          have hmpj := volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) j
          have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) j) ⁻¹'
              ({(q j : ℝ)} ×ˢ Set.univ) = {y : Fin 5 → ℝ | y j = (q j : ℝ)} := by
            ext y; simp
          rw [← hpre, hmpj.measure_preimage (by measurability)]
          change (volume.prod volume) ({(q j : ℝ)} ×ˢ Set.univ) = 0
          rw [Measure.prod_prod]
          simp
        have hsub_empty : S_Ioo \ S_Ioc = ∅ :=
          Set.sdiff_eq_empty.mpr fun y hy j _ => ⟨(hy j trivial).1, (hy j trivial).2.le⟩
        exact MeasureTheory.ae_eq_set.mpr ⟨by rw [hsub_empty, measure_empty], hnull⟩
      rw [← setIntegral_congr_set hae_set]
      have hcomp : ∫ y in S_Ioo, g y = ∫ x in toPi5 ⁻¹' S_Ioo, U.indicator f x := by
        have := mp_toPi5.setIntegral_preimage_emb toPi5.measurableEmbedding g S_Ioo
        simpa [g] using this.symm
      rw [hcomp, ← integral_indicator (boxEN_preimage _ _ ▸ boxEN_measurable _ _)]
      have hind_eq : (toPi5 ⁻¹' S_Ioo).indicator (U.indicator f) = (boxEN a b).indicator f := by
        ext x
        by_cases h1 : x ∈ boxEN a b
        · have hU : x ∈ U := fun j => ⟨lt_of_le_of_lt (le_max_left _ _) (h1 j).1,
            lt_of_lt_of_le (h1 j).2 (min_le_left _ _)⟩
          have hS : x ∈ toPi5 ⁻¹' S_Ioo := fun j _ => ⟨lt_of_le_of_lt (le_max_right _ _) (h1 j).1,
            lt_of_lt_of_le (h1 j).2 (min_le_right _ _)⟩
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem hU, Set.indicator_of_mem hS]
        · rw [Set.indicator_of_notMem h1]
          by_cases hS : x ∈ toPi5 ⁻¹' S_Ioo
          · rw [Set.indicator_of_mem hS]
            have hnotU : x ∉ U := fun hU => h1 fun j =>
              ⟨max_lt (hU j).1 (hS j trivial).1, lt_min (hU j).2 (hS j trivial).2⟩
            rw [Set.indicator_of_notMem hnotU]
          · rw [Set.indicator_of_notMem hS]
      rw [hind_eq, integral_indicator (boxEN_measurable a b)]
      exact hab0
    · push Not at hab
      obtain ⟨j₀, hj₀⟩ := hab
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hnotU : toPi5.symm y ∉ U := by
        intro hU
        have hyj := hy j₀ trivial
        have hUj := hU j₀
        have hlt_a : a j₀ < y j₀ := max_lt hUj.1 hyj.1
        have hle_b : y j₀ ≤ b j₀ := le_min hUj.2.le hyj.2
        linarith
      simp [g, Set.indicator_of_notMem hnotU]
  have hg0 : g =ᵐ[volume] 0 := ae_eq_zero_of_forall_rat_box_pi hg_int hrat
  have hf0 : U.indicator f =ᵐ[volume] 0 := by
    have := mp_toPi5.quasiMeasurePreserving.ae_eq_comp hg0
    refine this.mono fun x hx => ?_
    simpa [g] using hx
  rw [ae_restrict_iff' hU_meas]
  exact hf0.mono fun x hx hxU => by simpa [Set.indicator_of_mem hxU] using hx

/-- du Bois-Reymond lemma on any open set `O ⊆ EN 5`. -/
lemma ae_eq_zero_of_forall_testFunOn {O : Set (EN 5)} (hO : IsOpen O) {f : EN 5 → ℝ}
    (hf : IntegrableOn f O volume)
    (h0 : ∀ φ : EN 5 → ℝ, IsTestFunOn O φ → ∫ x in O, f x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict O), f x = 0 := by
  let Qs : Set ((Fin 5 → ℚ) × (Fin 5 → ℚ)) :=
    {pq | boxEN (fun j => (pq.1 j : ℝ)) (fun j => (pq.2 j : ℝ)) ⊆ O}
  have hcov : O = ⋃ pq ∈ Qs, boxEN (fun j => (pq.1 j : ℝ)) (fun j => (pq.2 j : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x hx
      have hr' : 0 < r / 3 := by linarith
      have hex_p : ∀ j : Fin 5, ∃ p : ℚ, x j - r / 3 < (p : ℝ) ∧ (p : ℝ) < x j := fun j =>
        exists_rat_btwn (by linarith)
      have hex_q : ∀ j : Fin 5, ∃ q : ℚ, x j < (q : ℝ) ∧ (q : ℝ) < x j + r / 3 := fun j =>
        exists_rat_btwn (by linarith)
      choose p hp1 hp2 using hex_p
      choose q hq1 hq2 using hex_q
      refine Set.mem_iUnion₂.mpr ⟨(p, q), ?_, fun j => ⟨hp2 j, hq1 j⟩⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖y - x‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ j : Fin 5, ‖(y - x) j‖ ^ 2 < (r / 3) ^ 2 := fun j => by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have h1 : |y j - x j| < r / 3 := by
            rw [abs_lt]; constructor <;> linarith [(hy j).1, (hy j).2, hp1 j, hq2 j]
          rw [← sq_abs (y j - x j)]
          nlinarith [abs_nonneg (y j - x j)]
        have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
          (fun j _ => hterm j)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        nlinarith
      nlinarith [norm_nonneg (y - x)]
    · intro hx
      obtain ⟨pq, hpq, hmem⟩ := Set.mem_iUnion₂.mp hx
      exact hpq hmem
  have hnull_box : ∀ pq ∈ Qs, volume ({x ∈ boxEN (fun j => (pq.1 j : ℝ)) (fun j => (pq.2 j : ℝ)) | f x ≠ 0}) = 0 := by
    intro pq hpq
    let A : Fin 5 → ℝ := fun j => (pq.1 j : ℝ)
    let B : Fin 5 → ℝ := fun j => (pq.2 j : ℝ)
    have hae := ae_eq_zero_of_forall_prodTest_boxEN A B (hf.mono_set hpq) fun ψ hψ => by
      let φ : EN 5 → ℝ := fun x => ∏ j : Fin 5, ψ j (x j)
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
        contDiff_finset_prod' Finset.univ (fun j (x : EN 5) => ψ j (x j)) fun j _ =>
          (hψ j).1.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
      let Kpi : Set (EN 5) := toPi5 ⁻¹' Set.univ.pi (fun j : Fin 5 => tsupport (ψ j))
      have hφ_supp_sub : tsupport φ ⊆ boxEN A B := by
        have hK_sub : Function.support φ ⊆ Kpi := fun x hx j _ =>
          subset_tsupport (ψ j) fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        have hK_closed : IsClosed Kpi :=
          (isClosed_set_pi fun j _ => isClosed_closure).preimage (EuclideanSpace.equiv (Fin 5) ℝ).continuous
        exact (closure_minimal hK_sub hK_closed).trans fun x hx j => (hψ j).2.2 (hx j trivial)
      have hφ_cs : HasCompactSupport φ := by
        have hcomp : IsCompact Kpi := by
          have h1 : IsCompact (Set.univ.pi fun j : Fin 5 => tsupport (ψ j)) :=
            isCompact_univ_pi fun j => (hψ j).2.1
          have h2 := h1.image (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous
          convert h2 using 1
          ext x
          simp only [Kpi, toPi5, Set.mem_preimage, Set.mem_univ_pi, Set.mem_image]
          exact ⟨fun h => ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ i => hyx ▸ hy i⟩
        exact HasCompactSupport.of_support_subset_isCompact hcomp fun x hx j _ =>
          subset_tsupport (ψ j) fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hφ_test : IsTestFunOn O φ := ⟨hφ_cd, hφ_cs, hφ_supp_sub.trans hpq⟩
      have hzero := h0 φ hφ_test
      have hcongr : ∫ x in boxEN A B, f x * φ x = ∫ x in O, f x * φ x := by
        rw [← integral_indicator (boxEN_measurable A B), ← integral_indicator hO.measurableSet]
        congr 1; ext x
        by_cases hx : x ∈ boxEN A B
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hpq hx)]
        · have hφ0 : φ x = 0 := by by_contra hne; exact hx (hφ_supp_sub (subset_tsupport φ hne))
          by_cases hxO : x ∈ O <;> simp [hx, hxO, hφ0]
      exact hcongr.trans hzero
    rw [ae_restrict_iff' (boxEN_measurable A B), ae_iff] at hae
    convert hae using 2
    ext x; simp [A, B]
  rw [ae_restrict_iff' hO.measurableSet, ae_iff]
  have hsub : {x : EN 5 | ¬(x ∈ O → f x = 0)} ⊆
      ⋃ pq ∈ Qs, {x ∈ boxEN (fun j => (pq.1 j : ℝ)) (fun j => (pq.2 j : ℝ)) | f x ≠ 0} := by
    intro x hx
    rw [Set.mem_ofPred_eq, Classical.not_imp] at hx
    have hx' := hx.1
    rw [hcov] at hx'
    obtain ⟨pq, hpq, hmem⟩ := Set.mem_iUnion₂.mp hx'
    exact Set.mem_iUnion₂.mpr ⟨pq, hpq, hmem, hx.2⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable Qs)).mpr hnull_box)

/-! ### Uniqueness of weak derivatives, linearity, and Hilbert space `H01B` -/

lemma l2_norm_sq_eq_integral (u : L2B) : ‖u‖ ^ 2 = ∫ x in B5, ((u : EN 5 → ℝ) x) ^ 2 := by
  have h1 : ‖u‖ ^ 2 = @inner ℝ L2B _ u u := (real_inner_self_eq_norm_sq u).symm
  rw [h1, L2.inner_def]
  congr 1; ext x; simp [sq]

lemma hasWeakDerivOn_unique {j : Fin 5} {u v₁ v₂ : L2B}
    (h1 : HasWeakDerivOn B5 j u v₁) (h2 : HasWeakDerivOn B5 j u v₂) : v₁ = v₂ := by
  apply Lp.ext
  have hint : IntegrableOn (fun x => (v₁ : EN 5 → ℝ) x - (v₂ : EN 5 → ℝ) x) B5 volume :=
    ((Lp.memLp v₁).integrable one_le_two).sub ((Lp.memLp v₂).integrable one_le_two)
  have hae := ae_eq_zero_of_forall_testFunOn B5_isOpen hint fun φ hφ => by
    have hi : ∀ v : L2B, IntegrableOn (fun x => (v : EN 5 → ℝ) x * φ x) B5 volume := fun v => by
      obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
      have hv1 : IntegrableOn (v : EN 5 → ℝ) B5 volume := (Lp.memLp v).integrable one_le_two
      refine (hv1.norm.const_mul (max M 0)).mono'
        ((Lp.aestronglyMeasurable v).mul hφ.1.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, mul_comm]
      by_cases hx : x ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
      · have hφ0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        rw [hφ0, norm_zero, zero_mul]; positivity
    have hsub : (fun x => ((v₁ : EN 5 → ℝ) x - (v₂ : EN 5 → ℝ) x) * φ x) =
        fun x => (v₁ : EN 5 → ℝ) x * φ x - (v₂ : EN 5 → ℝ) x * φ x := by ext x; ring
    rw [hsub, integral_sub (hi v₁) (hi v₂), h1 φ hφ, h2 φ hφ, sub_self]
  exact hae.mono fun x hx => sub_eq_zero.mp hx

lemma weakGrad_eq_of_hasWeakGradOn {u : L2B} {g : Fin 5 → L2B} (hg : HasWeakGradOn B5 u g) :
    weakGrad B5 u = g := by
  have hex : ∃ g' : Fin 5 → L2B, HasWeakGradOn B5 u g' := ⟨g, hg⟩
  unfold weakGrad
  rw [dif_pos hex]
  funext j
  exact hasWeakDerivOn_unique (hex.choose_spec j) (hg j)

lemma hasWeakGradOn_weakGrad {u : L2B} (hu : InH01 B5 u) : HasWeakGradOn B5 u (weakGrad B5 u) := by
  obtain ⟨g, hg, _⟩ := hu
  rwa [weakGrad_eq_of_hasWeakGradOn hg]

lemma hasWeakDerivOn_add {j : Fin 5} {u₁ u₂ v₁ v₂ : L2B}
    (h1 : HasWeakDerivOn B5 j u₁ v₁) (h2 : HasWeakDerivOn B5 j u₂ v₂) :
    HasWeakDerivOn B5 j (u₁ + u₂) (v₁ + v₂) := by
  intro φ hφ
  have hi_mul : ∀ (w : L2B) (ψ : EN 5 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      IntegrableOn (fun x => (w : EN 5 → ℝ) x * ψ x) B5 volume := fun w ψ hψ_cd hψ_cs => by
    obtain ⟨M, hM⟩ := hψ_cs.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    refine (((Lp.memLp w).integrable one_le_two).norm.const_mul (max M 0)).mono'
      ((Lp.aestronglyMeasurable w).mul hψ_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, mul_comm]
    by_cases hx : x ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
    · have hψ0 : ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
      rw [hψ0, norm_zero, zero_mul]; positivity
  have hL : (fun x => ((v₁ + v₂ : L2B) : EN 5 → ℝ) x * φ x) =ᵐ[μB]
      fun x => (v₁ : EN 5 → ℝ) x * φ x + (v₂ : EN 5 → ℝ) x * φ x :=
    (Lp.coeFn_add v₁ v₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, add_mul]
  have hR : (fun x => ((u₁ + u₂ : L2B) : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =ᵐ[μB]
      fun x => (u₁ : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) +
        (u₂ : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    (Lp.coeFn_add u₁ u₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, add_mul]
  rw [integral_congr_ae hL, integral_add (hi_mul v₁ φ hφ.1 hφ.2.1) (hi_mul v₂ φ hφ.1 hφ.2.1),
    h1 φ hφ, h2 φ hφ]
  have hR' : ∫ x in B5, ((u₁ + u₂ : L2B) : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      (∫ x in B5, (u₁ : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
      (∫ x in B5, (u₂ : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    rw [integral_congr_ae hR]
    exact integral_add
      (hi_mul u₁ (pderiv j φ) (contDiff_pderiv hφ.1 j) (hasCompactSupport_pderiv hφ.2.1 j))
      (hi_mul u₂ (pderiv j φ) (contDiff_pderiv hφ.1 j) (hasCompactSupport_pderiv hφ.2.1 j))
  rw [hR']; ring

lemma hasWeakDerivOn_smul {j : Fin 5} (c : ℝ) {u v : L2B} (h : HasWeakDerivOn B5 j u v) :
    HasWeakDerivOn B5 j (c • u) (c • v) := by
  intro φ hφ
  have hL : (fun x => ((c • v : L2B) : EN 5 → ℝ) x * φ x) =ᵐ[μB]
      fun x => c * ((v : EN 5 → ℝ) x * φ x) :=
    (Lp.coeFn_smul c v).mono fun x hx => by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hR : (fun x => ((c • u : L2B) : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =ᵐ[μB]
      fun x => c * ((u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    (Lp.coeFn_smul c u).mono fun x hx => by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hL, integral_congr_ae hR, integral_const_mul, integral_const_mul, h φ hφ]
  ring

lemma hasWeakDerivOn_zero (j : Fin 5) : HasWeakDerivOn B5 j (0 : L2B) (0 : L2B) := by
  intro φ _
  have h1 : (fun x => ((0 : L2B) : EN 5 → ℝ) x * φ x) =ᵐ[μB] fun _ => (0 : ℝ) :=
    (Lp.coeFn_zero ℝ 2 μB).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  have h2 : (fun x => ((0 : L2B) : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =ᵐ[μB]
      fun _ => (0 : ℝ) :=
    (Lp.coeFn_zero ℝ 2 μB).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_zero, neg_zero]

/-- Lift a continuous bounded function on `EN 5` to `L2B`. -/
noncomputable def toL2B_of_continuous_bounded (f : EN 5 → ℝ) (hf : Continuous f)
    (hbd : ∃ M : ℝ, ∀ x ∈ B5, |f x| ≤ M) : L2B :=
  let hmem : MemLp f 2 μB :=
    MemLp.of_bound hf.aestronglyMeasurable hbd.choose
      ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_eq_abs]; exact hbd.choose_spec x hx))
  hmem.toLp f

lemma toL2B_coeFn (f : EN 5 → ℝ) (hf : Continuous f) (hbd : ∃ M : ℝ, ∀ x ∈ B5, |f x| ≤ M) :
    (toL2B_of_continuous_bounded f hf hbd : EN 5 → ℝ) =ᵐ[μB] f := by
  unfold toL2B_of_continuous_bounded
  exact MemLp.coeFn_toLp _

/-- Every test function `φ ∈ C_c^∞(B5)` lies in `InH01 B5` with weak gradient `pderiv j φ`. -/
lemma testFun_mem_inH01 {φ : EN 5 → ℝ} (hφ : IsTestFunOn B5 φ) :
    ∃ (u : L2B) (g : Fin 5 → L2B),
      (u : EN 5 → ℝ) =ᵐ[μB] φ ∧
      (∀ j, (g j : EN 5 → ℝ) =ᵐ[μB] pderiv j φ) ∧
      HasWeakGradOn B5 u g ∧
      InH01 B5 u := by
  have hbd_cs : ∀ (ψ : EN 5 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∃ M : ℝ, ∀ x ∈ B5, |ψ x| ≤ M := fun ψ hcd hcs => by
    obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hcd.continuous.continuousOn
    refine ⟨max M 0, fun x _ => ?_⟩
    by_cases hx : x ∈ tsupport ψ
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · have hψ0 : ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
      rw [hψ0, abs_zero]; exact le_max_right _ _
  let u : L2B := toL2B_of_continuous_bounded φ hφ.1.continuous (hbd_cs φ hφ.1 hφ.2.1)
  let g : Fin 5 → L2B := fun j =>
    toL2B_of_continuous_bounded (pderiv j φ) (contDiff_pderiv hφ.1 j).continuous
      (hbd_cs (pderiv j φ) (contDiff_pderiv hφ.1 j) (hasCompactSupport_pderiv hφ.2.1 j))
  have hu_ae : (u : EN 5 → ℝ) =ᵐ[μB] φ := toL2B_coeFn _ _ _
  have hg_ae : ∀ j, (g j : EN 5 → ℝ) =ᵐ[μB] pderiv j φ := fun j => toL2B_coeFn _ _ _
  have hwg : HasWeakGradOn B5 u g := by
    intro j ψ hψ
    have hL : (fun x => (g j : EN 5 → ℝ) x * ψ x) =ᵐ[μB] fun x => pderiv j φ x * ψ x :=
      (hg_ae j).mono fun x hx => by dsimp only; rw [hx]
    have hR : (fun x => (u : EN 5 → ℝ) x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =ᵐ[μB]
        fun x => φ x * pderiv j ψ x :=
      hu_ae.mono fun x hx => by dsimp only [pderiv]; rw [hx]
    rw [integral_congr_ae hL, integral_congr_ae hR]
    have hres1 : ∫ x in B5, pderiv j φ x * ψ x = ∫ x : EN 5, pderiv j φ x * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have h0 : ψ x = 0 := by by_contra hne; exact hx (hψ.2.2 (subset_tsupport ψ hne))
        simp [h0]
    have hres2 : ∫ x in B5, φ x * pderiv j ψ x = ∫ x : EN 5, φ x * pderiv j ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have h0 : pderiv j ψ x = 0 := by
          by_contra hne; exact hx (hψ.2.2 (tsupport_pderiv_subset j (subset_tsupport _ hne)))
        simp [h0]
    rw [hres1, hres2]
    refine ibp_compact j hψ.1 hψ.2.1 hφ.1.continuous.continuousOn
      (contDiff_pderiv hφ.1 j).continuous.continuousOn fun x _ => ?_
    have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using (hφ.1.differentiable (by simp) x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  refine ⟨u, g, hu_ae, hg_ae, hwg, g, hwg, fun ε hε => ⟨φ, hφ, ?_⟩⟩
  have h0u : ∫ x in B5, ((u : EN 5 → ℝ) x - φ x) ^ 2 = 0 := by
    have hae : (fun x => ((u : EN 5 → ℝ) x - φ x) ^ 2) =ᵐ[μB] fun _ => (0 : ℝ) :=
      hu_ae.mono fun x hx => by dsimp only; rw [hx, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  have h0g : ∀ j : Fin 5, ∫ x in B5, ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 = 0 := fun j => by
    have hae : (fun x => ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) =ᵐ[μB]
        fun _ => (0 : ℝ) :=
      (hg_ae j).mono fun x hx => by dsimp only [pderiv] at hx ⊢; rw [hx, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [h0u]; simp_rw [h0g]; simp [sq_pos_of_pos hε]

lemma inH01_zero : InH01 B5 (0 : L2B) := by
  refine ⟨0, fun j => hasWeakDerivOn_zero j, fun ε hε => ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩⟩
  have h0 : ∫ x in B5, (((0 : L2B) : EN 5 → ℝ) x - (0 : EN 5 → ℝ) x) ^ 2 = 0 := by
    have hae : (fun x => (((0 : L2B) : EN 5 → ℝ) x - (0 : EN 5 → ℝ) x) ^ 2) =ᵐ[μB] fun _ => (0 : ℝ) :=
      (Lp.coeFn_zero ℝ 2 μB).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hf0 : ∀ j : Fin 5, ∫ x in B5, ((((0 : Fin 5 → L2B) j : L2B) : EN 5 → ℝ) x -
      fderiv ℝ (0 : EN 5 → ℝ) x (EuclideanSpace.single j 1)) ^ 2 = 0 := fun j => by
    have hae : (fun x => ((((0 : Fin 5 → L2B) j : L2B) : EN 5 → ℝ) x -
        fderiv ℝ (0 : EN 5 → ℝ) x (EuclideanSpace.single j 1)) ^ 2) =ᵐ[μB] fun _ => (0 : ℝ) :=
      (Lp.coeFn_zero ℝ 2 μB).mono fun x hx => by
        change (((0 : L2B) : EN 5 → ℝ) x - fderiv ℝ (0 : EN 5 → ℝ) x (EuclideanSpace.single j 1)) ^ 2 = 0
        have hfd : fderiv ℝ (0 : EN 5 → ℝ) x = 0 := fderiv_const_apply (0 : ℝ)
        rw [hx, Pi.zero_apply, hfd]
        simp
    rw [integral_congr_ae hae, integral_zero]
  rw [h0]; simp_rw [hf0]; simp [sq_pos_of_pos hε]

lemma inH01_add {u₁ u₂ : L2B} (h1 : InH01 B5 u₁) (h2 : InH01 B5 u₂) : InH01 B5 (u₁ + u₂) := by
  obtain ⟨g₁, hg₁, ha₁⟩ := h1
  obtain ⟨g₂, hg₂, ha₂⟩ := h2
  refine ⟨g₁ + g₂, fun j => hasWeakDerivOn_add (hg₁ j) (hg₂ j), fun ε hε => ?_⟩
  obtain ⟨φ₁, hφ₁, hε₁⟩ := ha₁ (ε / 2) (by linarith)
  obtain ⟨φ₂, hφ₂, hε₂⟩ := ha₂ (ε / 2) (by linarith)
  refine ⟨φ₁ + φ₂, ⟨hφ₁.1.add hφ₂.1, hφ₁.2.1.add hφ₂.2.1,
    (tsupport_add (f := φ₁) (g := φ₂)).trans (Set.union_subset hφ₁.2.2 hφ₂.2.2)⟩, ?_⟩
  have hsq_le : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
  have hint_sq : ∀ (w : L2B) (ψ : EN 5 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      IntegrableOn (fun x => ((w : EN 5 → ℝ) x - ψ x) ^ 2) B5 volume := fun w ψ hcd hcs => by
    obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hcd.continuous.continuousOn
    have hψ_mem : MemLp ψ 2 μB := MemLp.of_bound hcd.continuous.aestronglyMeasurable (max M 0)
      (ae_of_all _ fun x => by
        by_cases hx : x ∈ tsupport ψ
        · exact (hM x hx).trans (le_max_left _ _)
        · have h0 : ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          rw [h0, norm_zero]; exact le_max_right _ _)
    have hdiff : MemLp (fun x => (w : EN 5 → ℝ) x - ψ x) 2 μB := (Lp.memLp w).sub hψ_mem
    exact hdiff.integrable_sq
  have hu_le : ∫ x in B5, (((u₁ + u₂ : L2B) : EN 5 → ℝ) x - (φ₁ + φ₂) x) ^ 2 ≤
      2 * (∫ x in B5, ((u₁ : EN 5 → ℝ) x - φ₁ x) ^ 2) +
      2 * (∫ x in B5, ((u₂ : EN 5 → ℝ) x - φ₂ x) ^ 2) := by
    have hae : (fun x => (((u₁ + u₂ : L2B) : EN 5 → ℝ) x - (φ₁ + φ₂) x) ^ 2) =ᵐ[μB]
        fun x => (((u₁ : EN 5 → ℝ) x - φ₁ x) + ((u₂ : EN 5 → ℝ) x - φ₂ x)) ^ 2 :=
      (Lp.coeFn_add u₁ u₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, Pi.add_apply]; ring
    rw [integral_congr_ae hae]
    have hi1 := hint_sq u₁ φ₁ hφ₁.1 hφ₁.2.1
    have hi2 := hint_sq u₂ φ₂ hφ₂.1 hφ₂.2.1
    have hiL : IntegrableOn (fun x => (((u₁ : EN 5 → ℝ) x - φ₁ x) + ((u₂ : EN 5 → ℝ) x - φ₂ x)) ^ 2) B5 volume :=
      (hint_sq (u₁ + u₂) (φ₁ + φ₂) (hφ₁.1.add hφ₂.1) (hφ₁.2.1.add hφ₂.2.1)).congr hae
    calc ∫ x in B5, (((u₁ : EN 5 → ℝ) x - φ₁ x) + ((u₂ : EN 5 → ℝ) x - φ₂ x)) ^ 2
        ≤ ∫ x in B5, (2 * ((u₁ : EN 5 → ℝ) x - φ₁ x) ^ 2 + 2 * ((u₂ : EN 5 → ℝ) x - φ₂ x) ^ 2) :=
          integral_mono_ae hiL ((hi1.const_mul 2).add (hi2.const_mul 2)) (ae_of_all _ fun x => hsq_le _ _)
      _ = _ := by rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
  have hg_le : ∀ j : Fin 5,
      ∫ x in B5, (((g₁ + g₂) j : EN 5 → ℝ) x - fderiv ℝ (φ₁ + φ₂) x (EuclideanSpace.single j 1)) ^ 2 ≤
      2 * (∫ x in B5, ((g₁ j : EN 5 → ℝ) x - fderiv ℝ φ₁ x (EuclideanSpace.single j 1)) ^ 2) +
      2 * (∫ x in B5, ((g₂ j : EN 5 → ℝ) x - fderiv ℝ φ₂ x (EuclideanSpace.single j 1)) ^ 2) := fun j => by
    have hfd : ∀ x : EN 5, fderiv ℝ (φ₁ + φ₂) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ₁ x (EuclideanSpace.single j 1) + fderiv ℝ φ₂ x (EuclideanSpace.single j 1) := fun x => by
      rw [fderiv_add (hφ₁.1.differentiable (by simp) x) (hφ₂.1.differentiable (by simp) x)]; rfl
    have hae : (fun x => (((g₁ + g₂) j : EN 5 → ℝ) x - fderiv ℝ (φ₁ + φ₂) x (EuclideanSpace.single j 1)) ^ 2) =ᵐ[μB]
        fun x => (((g₁ j : EN 5 → ℝ) x - pderiv j φ₁ x) + ((g₂ j : EN 5 → ℝ) x - pderiv j φ₂ x)) ^ 2 :=
      (Lp.coeFn_add (g₁ j) (g₂ j)).mono fun x hx => by
        dsimp only; rw [Pi.add_apply, hx, Pi.add_apply, hfd x]; dsimp [pderiv]; ring
    rw [integral_congr_ae hae]
    have hi1 := hint_sq (g₁ j) (pderiv j φ₁) (contDiff_pderiv hφ₁.1 j) (hasCompactSupport_pderiv hφ₁.2.1 j)
    have hi2 := hint_sq (g₂ j) (pderiv j φ₂) (contDiff_pderiv hφ₂.1 j) (hasCompactSupport_pderiv hφ₂.2.1 j)
    have hiL := (hint_sq ((g₁ + g₂) j) (pderiv j (φ₁ + φ₂)) (contDiff_pderiv (hφ₁.1.add hφ₂.1) j)
      (hasCompactSupport_pderiv (hφ₁.2.1.add hφ₂.2.1) j)).congr hae
    calc ∫ x in B5, (((g₁ j : EN 5 → ℝ) x - pderiv j φ₁ x) + ((g₂ j : EN 5 → ℝ) x - pderiv j φ₂ x)) ^ 2
        ≤ ∫ x in B5, (2 * ((g₁ j : EN 5 → ℝ) x - pderiv j φ₁ x) ^ 2 +
            2 * ((g₂ j : EN 5 → ℝ) x - pderiv j φ₂ x) ^ 2) :=
          integral_mono_ae hiL ((hi1.const_mul 2).add (hi2.const_mul 2)) (ae_of_all _ fun x => hsq_le _ _)
      _ = 2 * (∫ x in B5, ((g₁ j : EN 5 → ℝ) x - pderiv j φ₁ x) ^ 2) +
          2 * (∫ x in B5, ((g₂ j : EN 5 → ℝ) x - pderiv j φ₂ x) ^ 2) := by
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
      _ = _ := rfl
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hg_le j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  nlinarith

lemma inH01_smul (c : ℝ) {u : L2B} (h : InH01 B5 u) : InH01 B5 (c • u) := by
  by_cases hc : c = 0
  · subst hc; simpa using inH01_zero
  · obtain ⟨g, hg, ha⟩ := h
    refine ⟨c • g, fun j => hasWeakDerivOn_smul c (hg j), fun ε hε => ?_⟩
    obtain ⟨φ, hφ, hε'⟩ := ha (ε / |c|) (div_pos hε (abs_pos.mpr hc))
    have hts_smul : tsupport (c • φ) ⊆ tsupport φ :=
      closure_mono fun x hx h0 => hx (by simp [h0])
    refine ⟨c • φ, ⟨hφ.1.const_smul c, hφ.2.1.smul_left, hts_smul.trans hφ.2.2⟩, ?_⟩
    have hu_eq : ∫ x in B5, (((c • u : L2B) : EN 5 → ℝ) x - (c • φ) x) ^ 2 =
        c ^ 2 * ∫ x in B5, ((u : EN 5 → ℝ) x - φ x) ^ 2 := by
      have hae : (fun x => (((c • u : L2B) : EN 5 → ℝ) x - (c • φ) x) ^ 2) =ᵐ[μB]
          fun x => c ^ 2 * ((u : EN 5 → ℝ) x - φ x) ^ 2 :=
        (Lp.coeFn_smul c u).mono fun x hx => by
          dsimp only; rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have hg_eq : ∀ j : Fin 5,
        ∫ x in B5, ((((c • g) j : L2B) : EN 5 → ℝ) x - fderiv ℝ (c • φ) x (EuclideanSpace.single j 1)) ^ 2 =
        c ^ 2 * ∫ x in B5, ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 := fun j => by
      have hfd : ∀ x : EN 5, fderiv ℝ (c • φ) x (EuclideanSpace.single j 1) =
          c * fderiv ℝ φ x (EuclideanSpace.single j 1) := fun x => by
        rw [fderiv_const_smul (hφ.1.differentiable (by simp) x)]; rfl
      have hae : (fun x => ((((c • g) j : L2B) : EN 5 → ℝ) x - fderiv ℝ (c • φ) x (EuclideanSpace.single j 1)) ^ 2) =ᵐ[μB]
          fun x => c ^ 2 * ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 :=
        (Lp.coeFn_smul c (g j)).mono fun x hx => by
          dsimp only; rw [Pi.smul_apply, hx, Pi.smul_apply, smul_eq_mul, hfd x]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hu_eq]; simp_rw [hg_eq]; rw [← Finset.mul_sum, ← mul_add]
    have hmul := mul_lt_mul_of_pos_left hε' (sq_pos_of_ne_zero hc)
    have hrhs : c ^ 2 * (ε / |c|) ^ 2 = ε ^ 2 := by rw [div_pow, sq_abs]; field_simp [hc]
    linarith

lemma weakGrad_zero : weakGrad B5 (0 : L2B) = 0 :=
  weakGrad_eq_of_hasWeakGradOn fun j => hasWeakDerivOn_zero j

lemma weakGrad_add {u₁ u₂ : L2B} (h1 : InH01 B5 u₁) (h2 : InH01 B5 u₂) :
    weakGrad B5 (u₁ + u₂) = weakGrad B5 u₁ + weakGrad B5 u₂ :=
  weakGrad_eq_of_hasWeakGradOn fun j =>
    hasWeakDerivOn_add (hasWeakGradOn_weakGrad h1 j) (hasWeakGradOn_weakGrad h2 j)

lemma weakGrad_smul (c : ℝ) {u : L2B} (h : InH01 B5 u) :
    weakGrad B5 (c • u) = c • weakGrad B5 u :=
  weakGrad_eq_of_hasWeakGradOn fun j => hasWeakDerivOn_smul c (hasWeakGradOn_weakGrad h j)

/-- Ambient `L²(B5) × (L²(B5))⁵` Hilbert space for the graph of `∇` on `H₀¹(B5)`. -/
abbrev H01Amb : Type := WithLp 2 (L2B × WithLp 2 (Fin 5 → L2B))

/-- `H₀¹(B5)` realized as a closed submodule of `H01Amb`, automatically inheriting
`InnerProductSpace ℝ` with zero instance diamonds! -/
noncomputable def H01Sub : Submodule ℝ H01Amb where
  carrier := { z : H01Amb | InH01 B5 (WithLp.ofLp z).1 ∧ WithLp.ofLp (WithLp.ofLp z).2 = weakGrad B5 (WithLp.ofLp z).1 }
  zero_mem' := ⟨inH01_zero, weakGrad_zero.symm⟩
  add_mem' {x y} hx hy := ⟨inH01_add hx.1 hy.1, by
    change WithLp.ofLp (WithLp.ofLp x).2 + WithLp.ofLp (WithLp.ofLp y).2 =
      weakGrad B5 ((WithLp.ofLp x).1 + (WithLp.ofLp y).1)
    rw [hx.2, hy.2, weakGrad_add hx.1 hy.1]⟩
  smul_mem' c {x} hx := ⟨inH01_smul c hx.1, by
    change c • WithLp.ofLp (WithLp.ofLp x).2 = weakGrad B5 (c • (WithLp.ofLp x).1)
    rw [hx.2, weakGrad_smul c hx.1]⟩

abbrev H01B : Type := H01Sub

noncomputable def H01B.mk (u : L2B) (hu : InH01 B5 u) : H01B :=
  ⟨WithLp.toLp 2 (u, WithLp.toLp 2 (weakGrad B5 u)), ⟨hu, rfl⟩⟩

noncomputable def H01B.val (u : H01B) : L2B := (WithLp.ofLp u.1).1

lemma H01B.mem (u : H01B) : InH01 B5 u.val := u.2.1

lemma H01B.grad_eq (u : H01B) : WithLp.ofLp (WithLp.ofLp u.1).2 = weakGrad B5 u.val := u.2.2

lemma H01B.mk_val (u : L2B) (hu : InH01 B5 u) : (H01B.mk u hu).val = u := rfl

lemma H01B.inner_eq (u v : H01B) :
    @inner ℝ H01B _ u v = @inner ℝ L2B _ u.val v.val + dirichletInner B5 u.val v.val := by
  change @inner ℝ H01Amb _ u.1 v.1 = _
  rw [WithLp.prod_inner_apply]
  have h2 : @inner ℝ (WithLp 2 (Fin 5 → L2B)) _ (WithLp.ofLp u.1).2 (WithLp.ofLp v.1).2 =
      dirichletInner B5 u.val v.val := by
    rw [PiLp.inner_apply, dirichletInner]
    refine Finset.sum_congr rfl fun j _ => ?_
    change @inner ℝ L2B _ (WithLp.ofLp (WithLp.ofLp u.1).2 j) (WithLp.ofLp (WithLp.ofLp v.1).2 j) = _
    rw [u.grad_eq, v.grad_eq]
  rw [h2]; rfl

lemma H01B.norm_sq_eq (u : H01B) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ∑ j : Fin 5, ‖weakGrad B5 u.val j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, H01B.inner_eq, real_inner_self_eq_norm_sq, dirichletInner]
  congr 1; exact Finset.sum_congr rfl fun j _ => real_inner_self_eq_norm_sq _

lemma H01B.val_norm_le (u : H01B) : ‖u.val‖ ≤ ‖u‖ := by
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [H01B.norm_sq_eq]
    have hnn : 0 ≤ ∑ j : Fin 5, ‖weakGrad B5 u.val j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  nlinarith [norm_nonneg u.val, norm_nonneg u]

lemma H01B.val_add (u v : H01B) : (u + v).val = u.val + v.val := rfl

lemma H01B.val_smul (c : ℝ) (u : H01B) : (c • u).val = c • u.val := rfl

lemma H01Sub_isClosed : IsClosed (H01Sub : Set H01Amb) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rw [Metric.mem_closure_iff] at hz
  let u : L2B := (WithLp.ofLp z).1
  let g : Fin 5 → L2B := WithLp.ofLp (WithLp.ofLp z).2
  have hwg : HasWeakGradOn B5 u g := by
    intro j φ hφ
    have hlim : ∀ ε : ℝ, 0 < ε →
        |(∫ x in B5, (g j : EN 5 → ℝ) x * φ x) +
          (∫ x in B5, (u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1))| < ε := by
      intro ε hε
      obtain ⟨φL, gφL, hφ_ae, hgφ_ae, _, _⟩ := testFun_mem_inH01 hφ
      let C : ℝ := ‖φL‖ + ‖gφL j‖ + 1
      have hC : 0 < C := by positivity
      obtain ⟨w, hw_mem, hdist⟩ := hz (ε / C) (div_pos hε hC)
      let v : H01B := ⟨w, hw_mem⟩
      have hv_wd := hasWeakGradOn_weakGrad v.mem j φ hφ
      have hsq_zw : ‖z - w‖ ^ 2 = ‖u - v.val‖ ^ 2 + ∑ i : Fin 5, ‖g i - weakGrad B5 v.val i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        have h2 : @inner ℝ (WithLp 2 (Fin 5 → L2B)) _ (WithLp.ofLp (z - w)).2 (WithLp.ofLp (z - w)).2 =
            ∑ i : Fin 5, ‖g i - weakGrad B5 v.val i‖ ^ 2 := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          change @inner ℝ L2B _ (g i - WithLp.ofLp (WithLp.ofLp w).2 i) (g i - WithLp.ofLp (WithLp.ofLp w).2 i) = _
          rw [hw_mem.2, real_inner_self_eq_norm_sq]; rfl
        rw [h2]; exact congrArg (· + _) (real_inner_self_eq_norm_sq (u - v.val))
      have hd_u : ‖u - v.val‖ < ε / C := by
        have h1 : ‖u - v.val‖ ≤ ‖z - w‖ := by
          have hnn : 0 ≤ ∑ i : Fin 5, ‖g i - weakGrad B5 v.val i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [norm_nonneg (u - v.val), norm_nonneg (z - w)]
        exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using hdist)
      have hd_g : ‖g j - weakGrad B5 v.val j‖ < ε / C := by
        have h1 : ‖g j - weakGrad B5 v.val j‖ ≤ ‖z - w‖ := by
          have hle := Finset.single_le_sum (f := fun i : Fin 5 => ‖g i - weakGrad B5 v.val i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          nlinarith [norm_nonneg (g j - weakGrad B5 v.val j), norm_nonneg (z - w), sq_nonneg ‖u - v.val‖]
        exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using hdist)
      have hdiff1 : (∫ x in B5, (g j : EN 5 → ℝ) x * φ x) -
          (∫ x in B5, (weakGrad B5 v.val j : EN 5 → ℝ) x * φ x) =
          @inner ℝ L2B _ (g j - weakGrad B5 v.val j) φL := by
        rw [L2.inner_def]
        have hae : (fun x => @inner ℝ ℝ _ (((g j - weakGrad B5 v.val j : L2B) : EN 5 → ℝ) x)
            ((φL : EN 5 → ℝ) x)) =ᵐ[μB]
            fun x => (g j : EN 5 → ℝ) x * φ x - (weakGrad B5 v.val j : EN 5 → ℝ) x * φ x := by
          filter_upwards [Lp.coeFn_sub (g j) (weakGrad B5 v.val j), hφ_ae] with x hsub hφx
          rw [hsub, Pi.sub_apply, hφx]; simp only [RCLike.inner_apply, conj_trivial]; ring
        rw [integral_congr_ae hae]
        have hi : ∀ w' : L2B, IntegrableOn (fun x => (w' : EN 5 → ℝ) x * φ x) B5 volume := fun w' => by
          have := L2.integrable_inner (𝕜 := ℝ) w' φL
          refine this.congr ?_
          filter_upwards [hφ_ae] with x hx
          simp only [RCLike.inner_apply, conj_trivial, hx]; ring
        rw [integral_sub (hi (g j)) (hi (weakGrad B5 v.val j))]
      have hdiff2 : (∫ x in B5, (u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) -
          (∫ x in B5, (v.val : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          @inner ℝ L2B _ (u - v.val) (gφL j) := by
        rw [L2.inner_def]
        have hae : (fun x => @inner ℝ ℝ _ (((u - v.val : L2B) : EN 5 → ℝ) x)
            ((gφL j : EN 5 → ℝ) x)) =ᵐ[μB]
            fun x => (u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) -
              (v.val : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
          filter_upwards [Lp.coeFn_sub u v.val, hgφ_ae j] with x hsub hgx
          rw [hsub, Pi.sub_apply, hgx]; simp only [RCLike.inner_apply, conj_trivial, pderiv]; ring
        rw [integral_congr_ae hae]
        have hi : ∀ w' : L2B, IntegrableOn (fun x => (w' : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) B5 volume := fun w' => by
          have := L2.integrable_inner (𝕜 := ℝ) w' (gφL j)
          refine this.congr ?_
          filter_upwards [hgφ_ae j] with x hx; simp [hx, pderiv, mul_comm]
        rw [integral_sub (hi u) (hi v.val)]
      have hsum : (∫ x in B5, (g j : EN 5 → ℝ) x * φ x) +
          (∫ x in B5, (u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          @inner ℝ L2B _ (g j - weakGrad B5 v.val j) φL + @inner ℝ L2B _ (u - v.val) (gφL j) := by
        linarith
      rw [hsum]
      calc |@inner ℝ L2B _ (g j - weakGrad B5 v.val j) φL + @inner ℝ L2B _ (u - v.val) (gφL j)|
          ≤ |@inner ℝ L2B _ (g j - weakGrad B5 v.val j) φL| + |@inner ℝ L2B _ (u - v.val) (gφL j)| := abs_add_le _ _
        _ ≤ ‖g j - weakGrad B5 v.val j‖ * ‖φL‖ + ‖u - v.val‖ * ‖gφL j‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ (ε / C) * ‖φL‖ + (ε / C) * ‖gφL j‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hd_g.le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hd_u.le (norm_nonneg _))
        _ < (ε / C) * C := by
            have : (ε / C) * ‖φL‖ + (ε / C) * ‖gφL j‖ = (ε / C) * (‖φL‖ + ‖gφL j‖) := by ring
            rw [this]
            exact mul_lt_mul_of_pos_left (by dsimp [C]; linarith) (div_pos hε hC)
        _ = ε := div_mul_cancel₀ ε hC.ne'
    have habs0 : |(∫ x in B5, (g j : EN 5 → ℝ) x * φ x) +
        (∫ x in B5, (u : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1))| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact (hlim ε hε).le) (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  have hu_mem : InH01 B5 u := by
    refine ⟨g, hwg, fun ε hε => ?_⟩
    obtain ⟨w, hw_mem, hdist⟩ := hz (ε / 2) (by linarith)
    let v : H01B := ⟨w, hw_mem⟩
    obtain ⟨gv, hgv, ha_v⟩ := v.mem
    have hgv_eq : gv = weakGrad B5 v.val := (weakGrad_eq_of_hasWeakGradOn hgv).symm
    obtain ⟨φ, hφ, hε_v⟩ := ha_v (ε / 2) (by linarith)
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨φL, gφL, hφ_ae, hgφ_ae, _, _⟩ := testFun_mem_inH01 hφ
    have hnorm_diff : (∫ x in B5, ((u : EN 5 → ℝ) x - φ x) ^ 2) +
        ∑ j : Fin 5, (∫ x in B5, ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) =
        ‖u - φL‖ ^ 2 + ∑ j : Fin 5, ‖g j - gφL j‖ ^ 2 := by
      have h1 : ∫ x in B5, ((u : EN 5 → ℝ) x - φ x) ^ 2 = ‖u - φL‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u φL, hφ_ae] with x hs hφx
        rw [hs, Pi.sub_apply, hφx]
      have h2 : ∀ j : Fin 5, ∫ x in B5, ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 =
          ‖g j - gφL j‖ ^ 2 := fun j => by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (g j) (gφL j), hgφ_ae j] with x hs hgx
        rw [hs, Pi.sub_apply, hgx]; rfl
      rw [h1]; congr 1; exact Finset.sum_congr rfl fun j _ => h2 j
    have hnorm_v : (∫ x in B5, ((v.val : EN 5 → ℝ) x - φ x) ^ 2) +
        ∑ j : Fin 5, (∫ x in B5, ((gv j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) =
        ‖v.val - φL‖ ^ 2 + ∑ j : Fin 5, ‖weakGrad B5 v.val j - gφL j‖ ^ 2 := by
      rw [hgv_eq]
      have h1 : ∫ x in B5, ((v.val : EN 5 → ℝ) x - φ x) ^ 2 = ‖v.val - φL‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v.val φL, hφ_ae] with x hs hφx
        rw [hs, Pi.sub_apply, hφx]
      have h2 : ∀ j : Fin 5, ∫ x in B5, ((weakGrad B5 v.val j : EN 5 → ℝ) x -
          fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 = ‖weakGrad B5 v.val j - gφL j‖ ^ 2 := fun j => by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (weakGrad B5 v.val j) (gφL j), hgφ_ae j] with x hs hgx
        rw [hs, Pi.sub_apply, hgx]; rfl
      rw [h1]; congr 1; exact Finset.sum_congr rfl fun j _ => h2 j
    let zφ : H01Amb := WithLp.toLp 2 (φL, WithLp.toLp 2 gφL)
    have hsq_z : ‖z - zφ‖ ^ 2 = ‖u - φL‖ ^ 2 + ∑ j : Fin 5, ‖g j - gφL j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      have h2 : @inner ℝ (WithLp 2 (Fin 5 → L2B)) _ (WithLp.ofLp (z - zφ)).2 (WithLp.ofLp (z - zφ)).2 =
          ∑ j : Fin 5, ‖g j - gφL j‖ ^ 2 := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ => real_inner_self_eq_norm_sq _
      rw [h2]; exact congrArg (· + _) (real_inner_self_eq_norm_sq (u - φL))
    have hsq_v : ‖w - zφ‖ ^ 2 = ‖v.val - φL‖ ^ 2 + ∑ j : Fin 5, ‖weakGrad B5 v.val j - gφL j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      have h2 : @inner ℝ (WithLp 2 (Fin 5 → L2B)) _ (WithLp.ofLp (w - zφ)).2 (WithLp.ofLp (w - zφ)).2 =
          ∑ j : Fin 5, ‖weakGrad B5 v.val j - gφL j‖ ^ 2 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change @inner ℝ L2B _ (WithLp.ofLp (WithLp.ofLp w).2 j - gφL j)
          (WithLp.ofLp (WithLp.ofLp w).2 j - gφL j) = _
        rw [hw_mem.2, real_inner_self_eq_norm_sq]; rfl
      rw [h2]; exact congrArg (· + _) (real_inner_self_eq_norm_sq (v.val - φL))
    rw [hnorm_v, ← hsq_v] at hε_v
    have hv_lt : ‖w - zφ‖ < ε / 2 := by nlinarith [norm_nonneg (w - zφ)]
    have hz_lt : ‖z - zφ‖ < ε := by
      have htri : ‖z - zφ‖ ≤ ‖z - w‖ + ‖w - zφ‖ := by
        have : z - zφ = (z - w) + (w - zφ) := by abel
        rw [this]; exact norm_add_le _ _
      rw [dist_eq_norm] at hdist
      linarith
    rw [hnorm_diff, ← hsq_z]
    nlinarith [norm_nonneg (z - zφ)]
  exact ⟨hu_mem, (weakGrad_eq_of_hasWeakGradOn hwg).symm⟩

instance : CompleteSpace H01B := H01Sub_isClosed.completeSpace_coe

/-! ## Part 2: Compact Self-Adjoint Resolvent `R = (I - Δ_D)⁻¹` on `L²(B5)` & Spectral Theorem -/

/-- The Riesz representation resolvent `T : L2B → H01B` solving `⟨T f, φ⟩_{H¹} = ⟨f, φ⟩_{L²}`. -/
noncomputable def resolventH01 (f : L2B) : H01B :=
  (InnerProductSpace.toDual ℝ H01B).symm
    (LinearMap.mkContinuous
      { toFun := fun φ : H01B => @inner ℝ L2B _ f φ.val
        map_add' := fun φ₁ φ₂ => inner_add_right _ _ _
        map_smul' := fun c φ => by
          simp only [H01B.val_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      ‖f‖ (fun φ => by
        simp only [LinearMap.coe_mk]
        calc ‖@inner ℝ L2B _ f φ.val‖ ≤ ‖f‖ * ‖φ.val‖ := norm_inner_le_norm _ _
          _ ≤ ‖f‖ * ‖φ‖ := mul_le_mul_of_nonneg_left (H01B.val_norm_le φ) (norm_nonneg _)))

lemma resolventH01_spec (f : L2B) (φ : H01B) :
    @inner ℝ H01B _ (resolventH01 f) φ = @inner ℝ L2B _ f φ.val := by
  unfold resolventH01
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma resolventH01_norm_le (f : L2B) : ‖resolventH01 f‖ ≤ ‖f‖ := by
  have h1 := resolventH01_spec f (resolventH01 f)
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ‖resolventH01 f‖ ^ 2 ≤ ‖f‖ * ‖resolventH01 f‖ := by
    calc ‖resolventH01 f‖ ^ 2 = @inner ℝ L2B _ f (resolventH01 f).val := h1
      _ ≤ ‖f‖ * ‖(resolventH01 f).val‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * ‖resolventH01 f‖ := mul_le_mul_of_nonneg_left (H01B.val_norm_le _) (norm_nonneg _)
  nlinarith [norm_nonneg (resolventH01 f), norm_nonneg f]

/-- The resolvent `R = (I - Δ_D)⁻¹` as a bounded linear operator `L2B →L[ℝ] L2B`. -/
noncomputable def resolventR : L2B →L[ℝ] L2B :=
  LinearMap.mkContinuous
    { toFun := fun f => (resolventH01 f).val
      map_add' := fun f₁ f₂ => by
        have h : resolventH01 (f₁ + f₂) = resolventH01 f₁ + resolventH01 f₂ := by
          apply ext_inner_right ℝ; intro φ
          rw [resolventH01_spec, inner_add_left, inner_add_left, resolventH01_spec, resolventH01_spec]
        exact congrArg H01B.val h
      map_smul' := fun c f => by
        have h : resolventH01 (c • f) = c • resolventH01 f := by
          apply ext_inner_right ℝ; intro φ
          rw [resolventH01_spec, real_inner_smul_left, ← resolventH01_spec f φ]
          exact (real_inner_smul_left (F := H01B) (resolventH01 f) φ c).symm
        exact congrArg H01B.val h }
    1 (fun f => by
      simp only [one_mul]
      exact (H01B.val_norm_le _).trans (resolventH01_norm_le f))

lemma resolventR_apply (f : L2B) : resolventR f = (resolventH01 f).val := rfl

lemma resolventR_mem_inH01 (f : L2B) : InH01 B5 (resolventR f) := (resolventH01 f).mem

lemma resolventR_selfAdjoint (f g : L2B) :
    @inner ℝ L2B _ (resolventR f) g = @inner ℝ L2B _ f (resolventR g) := by
  rw [resolventR_apply, resolventR_apply, real_inner_comm g (resolventH01 f).val,
    ← resolventH01_spec g (resolventH01 f), real_inner_comm (resolventH01 f) (resolventH01 g),
    resolventH01_spec f (resolventH01 g)]

lemma resolventR_pos {f : L2B} (hf : f ≠ 0) : 0 < @inner ℝ L2B _ (resolventR f) f := by
  have h1 : @inner ℝ L2B _ (resolventR f) f = ‖resolventH01 f‖ ^ 2 := by
    rw [resolventR_apply, real_inner_comm, ← resolventH01_spec f (resolventH01 f),
      real_inner_self_eq_norm_sq]
  rw [h1]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 => hf ?_)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μB).symm
  refine ae_eq_zero_of_forall_testFunOn B5_isOpen ((Lp.memLp f).integrable one_le_two) fun φ hφ => ?_
  obtain ⟨u, _, hu_ae, _, _, hu_mem⟩ := testFun_mem_inH01 hφ
  have hip : @inner ℝ L2B _ f u = 0 := by
    have := resolventH01_spec f (H01B.mk u hu_mem)
    rw [h0, inner_zero_left] at this
    exact this.symm
  rw [L2.inner_def] at hip
  have hae : (fun x => (f : EN 5 → ℝ) x * φ x) =ᵐ[μB]
      fun x => @inner ℝ ℝ _ ((f : EN 5 → ℝ) x) ((u : EN 5 → ℝ) x) :=
    hu_ae.mono fun x hx => by simp [hx, mul_comm]
  rw [integral_congr_ae hae]; exact hip

lemma resolventR_norm_le (f : L2B) : ‖resolventR f‖ ≤ ‖f‖ :=
  (H01B.val_norm_le _).trans (resolventH01_norm_le f)

/-! ### Complex Fourier Basis on `(-2, 2)⁵` & Rellich–Kondrachov Compactness -/

def box5 : Set (Fin 5 → ℝ) := Set.univ.pi fun _ : Fin 5 => Set.Ioo (-2 : ℝ) 2

lemma box5_measurable : MeasurableSet box5 := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

noncomputable abbrev μBox5 : Measure (Fin 5 → ℝ) := volume.restrict box5

lemma box5_vol : volume box5 = (4 : ℝ≥0∞) ^ 5 := by
  change (Measure.pi fun _ : Fin 5 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 5 => Set.Ioo (-2 : ℝ) 2) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo]
  have h4 : ENNReal.ofReal ((2 : ℝ) - (-2 : ℝ)) = 4 := by norm_num
  simp only [sub_neg_eq_add]
  have h4' : ENNReal.ofReal ((2 : ℝ) + 2) = 4 := by norm_num
  simp [h4']

instance isFiniteMeasure_μBox5 : IsFiniteMeasure μBox5 := ⟨by
  simp only [μBox5, Measure.restrict_apply_univ, box5_vol]
  exact ENNReal.pow_lt_top (by norm_num)⟩

abbrev L2Box5C : Type := Lp ℂ 2 μBox5

/-- Complex Fourier mode `e_k(x) = 32⁻¹ exp(i (π/2) k · x)` on `(-2, 2)⁵`. -/
noncomputable def fModeFun (k : Fin 5 → ℤ) (x : Fin 5 → ℝ) : ℂ :=
  (((32 : ℝ)⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (k j : ℝ) * x j : ℝ) : ℂ))

lemma fModeFun_memLp (k : Fin 5 → ℤ) : MemLp (fModeFun k) 2 μBox5 := by
  refine MemLp.of_bound (by unfold fModeFun; fun_prop : Continuous (fModeFun k)).aestronglyMeasurable
    (32 : ℝ)⁻¹ (ae_of_all _ fun x => ?_)
  unfold fModeFun
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

noncomputable def fMode (k : Fin 5 → ℤ) : L2Box5C := (fModeFun_memLp k).toLp (fModeFun k)

lemma fMode_coeFn (k : Fin 5 → ℤ) : (fMode k : (Fin 5 → ℝ) → ℂ) =ᵐ[μBox5] fModeFun k :=
  (fModeFun_memLp k).coeFn_toLp

private lemma integral_pi_prod_box2 :
    ∀ {N : ℕ} (f : Fin N → ℝ → ℂ), (∀ j, Continuous (f j)) →
      ∫ x in Set.univ.pi (fun _ : Fin N => Set.Ioo (-2 : ℝ) 2), (∏ j : Fin N, f j (x j)) =
      ∏ j : Fin N, ∫ t in Set.Ioo (-2 : ℝ) 2, f j t
  | 0, _, _ => by
    have huniv : Set.univ.pi (fun _ : Fin 0 => Set.Ioo (-2 : ℝ) 2) = Set.univ := by ext x; simp
    rw [huniv, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by simp [Measure.real, volume]
    change (volume : Measure (Fin 0 → ℝ)).real Set.univ • (1 : ℂ) = 1
    rw [hvol]; simp
  | N + 1, f, hf => by
    let e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    let S' : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Ioo (-2 : ℝ) 2
    have hS'_meas : MeasurableSet S' := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hpre : e.symm ⁻¹' (Set.univ.pi fun _ : Fin (N + 1) => Set.Ioo (-2 : ℝ) 2) =
        Set.Ioo (-2 : ℝ) 2 ×ˢ S' := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, S']
      constructor
      · intro h; exact ⟨by simpa [e] using h 0, fun j => by simpa [e] using h j.succ⟩
      · rintro ⟨ht, hy⟩ j; refine Fin.cases ?_ ?_ j
        · simpa [e] using ht
        · intro i; simpa [e] using hy i
    have hcomp_eq : (∫ x in Set.univ.pi (fun _ : Fin (N + 1) => Set.Ioo (-2 : ℝ) 2),
          ∏ j : Fin (N + 1), f j (x j)) =
        ∫ z in Set.Ioo (-2 : ℝ) 2 ×ˢ S', f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j) ∂(volume.prod volume) := by
      rw [← hpre, ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding]
      refine setIntegral_congr_fun ((measurableSet_Ioo.prod hS'_meas).congr hpre.symm) fun z _ => ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hcomp_eq]
    have hprod_int : Integrable (fun z : ℝ × (Fin N → ℝ) => f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j))
        ((volume.restrict (Set.Ioo (-2 : ℝ) 2)).prod (volume.restrict S')) := by
      have h1 : Integrable (f 0) (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
        ((hf 0).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hcont2 : Continuous (fun y : Fin N → ℝ => ∏ j : Fin N, f j.succ (y j)) :=
        continuous_finsetProd _ fun (j : Fin N) _ => (hf j.succ).comp (continuous_apply j)
      have h2 : Integrable (fun y : Fin N → ℝ => ∏ j : Fin N, f j.succ (y j)) (volume.restrict S') :=
        (hcont2.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
          (fun y hy j _ => ⟨(hy j trivial).1.le, (hy j trivial).2.le⟩)
      exact h1.mul_prod h2
    have hres : (volume.prod volume).restrict (Set.Ioo (-2 : ℝ) 2 ×ˢ S') =
        (volume.restrict (Set.Ioo (-2 : ℝ) 2)).prod (volume.restrict S') :=
      (Measure.prod_restrict (Set.Ioo (-2 : ℝ) 2) S').symm
    change (∫ z, f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j) ∂((volume.prod volume).restrict (Set.Ioo (-2 : ℝ) 2 ×ˢ S'))) = _
    rw [hres, integral_prod _ hprod_int, Fin.prod_univ_succ]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, integral_pi_prod_box2 (fun j => f j.succ) (fun j => hf j.succ)]

private lemma integral_exp_I_int_box2 (n : ℤ) :
    (∫ t in Set.Ioo (-2 : ℝ) 2, Complex.exp (Complex.I * (((n : ℝ) * Real.pi / 2 * t : ℝ) : ℂ))) =
    if n = 0 then (4 : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, ↓reduceIte]
    norm_num
  · rw [if_neg hn]
    let ω : ℝ := (n : ℝ) * Real.pi / 2
    have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) two_ne_zero
    have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
    have hF : ∀ t : ℝ, HasDerivAt F (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((ω * s : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
        have hm : HasDerivAt (fun s : ℝ => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
        simpa using hm.ofReal_comp.const_mul Complex.I
      exact (h1.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv (by rw [mul_div_cancel_right₀ _ hIω])
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -2) (b := 2)
      (fun t _ => hF t) (hcont.intervalIntegrable (-2) 2)]
    dsimp [F]
    have hplus : ω * 2 = (n : ℝ) * Real.pi := by dsimp [ω]; ring
    have hminus : ω * (-2) = -((n : ℝ) * Real.pi) := by dsimp [ω]; ring
    rw [hplus, hminus]
    have hexp_eq : Complex.exp (Complex.I * (((n : ℝ) * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-((n : ℝ) * Real.pi) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨n, ?_⟩; push_cast; ring
    rw [hexp_eq, sub_self]

lemma fMode_orthonormal : Orthonormal ℂ fMode := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [L2.inner_def]
  have hae : (fun x => @inner ℂ ℂ _ ((fMode k : (Fin 5 → ℝ) → ℂ) x) ((fMode m : (Fin 5 → ℝ) → ℂ) x)) =ᵐ[μBox5]
      fun x => ((1024 : ℂ)⁻¹) *
        ∏ j : Fin 5, Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / 2 * x j : ℝ) : ℂ)) := by
    filter_upwards [fMode_coeFn k, fMode_coeFn m] with x hk hm
    rw [hk, hm]
    unfold fModeFun
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    have hprod : (∏ j : Fin 5, Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / 2 * x j : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (m j : ℝ) * x j : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (k j : ℝ) * x j : ℝ) : ℂ))) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hsum : (∑ j : Fin 5, Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / 2 * x j : ℝ) : ℂ)) =
          Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, ((m j : ℝ) * x j - (k j : ℝ) * x j) : ℝ) : ℂ) := by
        rw [← Finset.mul_sum]; congr 1; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, Finset.sum_sub_distrib]; push_cast; ring
    rw [hprod]
    have h32 : (((32 : ℝ)⁻¹ : ℝ) : ℂ) * (((32 : ℝ)⁻¹ : ℝ) : ℂ) = (1024 : ℂ)⁻¹ := by norm_num
    linear_combination h32 * (Complex.exp (Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (m j : ℝ) * x j : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (k j : ℝ) * x j : ℝ) : ℂ))))
  rw [integral_congr_ae hae, integral_const_mul]
  change ((1024 : ℂ)⁻¹) * ∫ x in Set.univ.pi (fun _ : Fin 5 => Set.Ioo (-2 : ℝ) 2),
      ∏ j : Fin 5, Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / 2 * x j : ℝ) : ℂ)) = _
  rw [integral_pi_prod_box2 (fun j t => Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / 2 * t : ℝ) : ℂ)))
      (fun _ => by fun_prop)]
  simp_rw [integral_exp_I_int_box2]
  by_cases hkm : k = m
  · subst hkm; simp; norm_num
  · rw [if_neg hkm]
    have hex : ∃ j : Fin 5, m j - k j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hkm (funext fun j => (sub_eq_zero.mp (hall j)).symm)
    obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀), mul_zero]

lemma fMode_orthogonal_eq_bot : (Submodule.span ℂ (Set.range fMode))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hinner0 : ∀ k : Fin 5 → ℤ, @inner ℂ L2Box5C _ (fMode k) g = 0 := fun k =>
    (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
  let X := Fin 5 → Circle
  let E : (Fin 5 → ℤ) → C(X, ℂ) := fun k =>
    ⟨fun z => ∏ j : Fin 5, ((z j : ℂ) ^ (k j)),
      continuous_finsetProd _ fun j _ =>
        Continuous.zpow₀ (continuous_subtype_val.comp (continuous_apply j)) (k j)
          (fun z => Or.inl (Circle.coe_ne_zero (z j)))⟩
  have hE_mul : ∀ k m : Fin 5 → ℤ, E k * E m = E (k + m) := fun k m => by
    ext z; simp only [ContinuousMap.mul_apply, E, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
    refine Finset.prod_congr rfl fun j _ => (zpow_add₀ (Circle.coe_ne_zero (z j)) (k j) (m j)).symm
  have hE_star : ∀ k : Fin 5 → ℤ, star (E k) = E (-k) := fun k => by
    ext z; simp only [ContinuousMap.star_apply, E, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconj_inv : (starRingEnd ℂ) (z j : ℂ) = (z j : ℂ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [Complex.star_def, map_zpow₀, hconj_inv, inv_zpow, zpow_neg]
  let A_alg : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := (Submodule.span ℂ (Set.range E) : Set C(X, ℂ))
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun c => by
        have h1 : algebraMap ℂ C(X, ℂ) c = c • E 0 := by ext z; simp [E]
        rw [h1]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      mul_mem' := by
        intro f₁ f₂ hf₁ hf₂
        induction hf₁ using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨k, rfl⟩
          induction hf₂ using Submodule.span_induction with
          | mem y hy => rcases hy with ⟨m, rfl⟩; rw [hE_mul]; exact Submodule.subset_span ⟨k + m, rfl⟩
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      star_mem' := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem x hx => rcases hx with ⟨k, rfl⟩; rw [hE_star]; exact Submodule.subset_span ⟨-k, rfl⟩
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c x _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih }
  have hsep : A_alg.SeparatesPoints := by
    intro z w hne
    have hex : ∃ j : Fin 5, z j ≠ w j := by by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨E (Pi.single j₀ (1 : ℤ)), ⟨E (Pi.single j₀ (1 : ℤ)), Submodule.subset_span ⟨Pi.single j₀ (1 : ℤ), rfl⟩, rfl⟩, ?_⟩
    have hval : ∀ u : X, E (Pi.single j₀ (1 : ℤ)) u = (u j₀ : ℂ) := fun u => by
      change (∏ j : Fin 5, ((u j : ℂ) ^ ((Pi.single j₀ (1 : ℤ) : Fin 5 → ℤ) j))) = (u j₀ : ℂ)
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hval z, hval w]
    exact fun heq => hj₀ (Subtype.ext heq)
  have hdense : A_alg.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg hsep
  let q : (Fin 5 → ℝ) → X := fun x j => Circle.exp (Real.pi / 2 * x j)
  have hq_cont : Continuous q :=
    continuous_pi fun j => Circle.exp.continuous.comp (continuous_const.mul (continuous_apply j))
  have hE_orth : ∀ k : Fin 5 → ℤ, ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * E k (q x) = 0 := by
    intro k
    have h0 := hinner0 (-k)
    rw [L2.inner_def] at h0
    have hae : (fun x => @inner ℂ ℂ _ ((fMode (-k) : (Fin 5 → ℝ) → ℂ) x) ((g : (Fin 5 → ℝ) → ℂ) x)) =ᵐ[μBox5]
        fun x => (((32 : ℝ)⁻¹ : ℝ) : ℂ) * ((g : (Fin 5 → ℝ) → ℂ) x * E k (q x)) := by
      filter_upwards [fMode_coeFn (-k)] with x hk
      rw [hk]; unfold fModeFun
      simp only [RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg, neg_neg]
      have hE_eq : E k (q x) = Complex.exp (Complex.I * (((Real.pi / 2) * ∑ j : Fin 5, (k j : ℝ) * x j : ℝ) : ℂ)) := by
        change (∏ j : Fin 5, ((Circle.exp (Real.pi / 2 * x j) : ℂ) ^ (k j))) = _
        have h1 : ∀ j : Fin 5, (Circle.exp (Real.pi / 2 * x j) : ℂ) ^ (k j) =
            Complex.exp (Complex.I * (((Real.pi / 2) * ((k j : ℝ) * x j) : ℝ) : ℂ)) := fun j => by
          rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
        simp_rw [h1, ← Complex.exp_sum]; congr 1; rw [← Finset.mul_sum]; congr 1
        push_cast; rw [Finset.mul_sum]
      rw [hE_eq]; ring
    rw [integral_congr_ae hae, integral_const_mul] at h0
    have hc_ne : (((32 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  have hg_int : IntegrableOn (g : (Fin 5 → ℝ) → ℂ) box5 volume := (Lp.memLp g).integrable one_le_two
  have hP_orth : ∀ P : C(X, ℂ), P ∈ A_alg → ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * P (q x) = 0 := by
    intro P hP
    change P ∈ Submodule.span ℂ (Set.range E) at hP
    induction hP using Submodule.span_induction with
    | mem F hF => rcases hF with ⟨k, rfl⟩; exact hE_orth k
    | zero => simp
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      have hi : ∀ F : C(X, ℂ), IntegrableOn (fun x => (g : (Fin 5 → ℝ) → ℂ) x * F (q x)) box5 volume := fun F => by
        refine (hg_int.norm.const_mul ‖F‖).mono'
          ((Lp.aestronglyMeasurable g).mul (F.continuous.comp hq_cont).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm F (q x)) (norm_nonneg _)
      have hadd : (fun x => (g : (Fin 5 → ℝ) → ℂ) x * (F₁ + F₂) (q x)) =
          fun x => (g : (Fin 5 → ℝ) → ℂ) x * F₁ (q x) + (g : (Fin 5 → ℝ) → ℂ) x * F₂ (q x) := by ext x; simp [mul_add]
      rw [hadd, integral_add (hi F₁) (hi F₂), ih₁, ih₂, add_zero]
    | smul c F _ ih =>
      have hsm : (fun x => (g : (Fin 5 → ℝ) → ℂ) x * (c • F) (q x)) =
          fun x => c * ((g : (Fin 5 → ℝ) → ℂ) x * F (q x)) := by ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hsm, integral_const_mul, ih, mul_zero]
  have hF_orth : ∀ F : C(X, ℂ), ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * F (q x) = 0 := by
    intro F
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    let M : ℝ := (∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x‖) + 1
    have hM : 0 < M := by
      have hnn : 0 ≤ ∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x‖ := integral_nonneg fun _ => norm_nonneg _
      linarith
    have hmem : F ∈ closure (A_alg : Set C(X, ℂ)) := by
      have : F ∈ (A_alg.topologicalClosure : Set C(X, ℂ)) := by rw [hdense]; trivial
      exact this
    obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / M) (div_pos hε hM)
    have hdiff_eq : (∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * F (q x)) =
        ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * (F (q x) - P (q x)) := by
      have hi : ∀ H : C(X, ℂ), IntegrableOn (fun x => (g : (Fin 5 → ℝ) → ℂ) x * H (q x)) box5 volume := fun H => by
        refine (hg_int.norm.const_mul ‖H‖).mono'
          ((Lp.aestronglyMeasurable g).mul (H.continuous.comp hq_cont).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm H (q x)) (norm_nonneg _)
      have hsub : (fun x => (g : (Fin 5 → ℝ) → ℂ) x * (F (q x) - P (q x))) =
          fun x => (g : (Fin 5 → ℝ) → ℂ) x * F (q x) - (g : (Fin 5 → ℝ) → ℂ) x * P (q x) := by ext x; ring
      rw [hsub, integral_sub (hi F) (hi P), hP_orth P hP_mem, sub_zero]
    rw [hdiff_eq]
    have hle : ‖∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * (F (q x) - P (q x))‖ ≤
        (ε / M) * ∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x‖ := by
      calc ‖∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * (F (q x) - P (q x))‖
        ≤ ∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x * (F (q x) - P (q x))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in box5, (ε / M) * ‖(g : (Fin 5 → ℝ) → ℂ) x‖ := by
          refine integral_mono_ae ?_ (hg_int.norm.const_mul (ε / M)) (ae_of_all _ fun x => ?_)
          · refine (hg_int.norm.const_mul ‖F - P‖).mono'
              (((Lp.aestronglyMeasurable g).mul ((F - P).continuous.comp hq_cont).aestronglyMeasurable).norm)
              (ae_of_all _ fun x => ?_)
            rw [norm_norm, norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (F - P) (q x)) (norm_nonneg _)
          · dsimp only; rw [norm_mul, mul_comm]
            have hd : ‖F (q x) - P (q x)‖ ≤ ε / M :=
              (ContinuousMap.norm_coe_le_norm (F - P) (q x)).trans (by simpa [dist_eq_norm] using hP_dist.le)
            exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
        _ = (ε / M) * ∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x‖ := integral_const_mul _ _
    have hlt : (ε / M) * ∫ x in box5, ‖(g : (Fin 5 → ℝ) → ℂ) x‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]; dsimp [M]; nlinarith
    exact hle.trans hlt
  -- Pull back to real & imaginary parts on `boxEN (-2) 2` via `ae_eq_zero_of_forall_prodTest_boxEN`!
  have hcomp_zero : ∀ φ : (Fin 5 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ box5 →
      ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * ((φ x : ℝ) : ℂ) = 0 := by
    intro φ hφ_cd hφ_cs hsupp
    let invq : X → (Fin 5 → ℝ) := fun z j => (2 / Real.pi) * Complex.arg (z j : ℂ)
    let Ffun : X → ℂ := fun z => if ∀ j : Fin 5, (z j : ℂ) ≠ -1 then ((φ (invq z) : ℝ) : ℂ) else 0
    have hinv_q : ∀ x ∈ box5, (∀ j : Fin 5, (q x j : ℂ) ≠ -1) ∧ invq (q x) = x := by
      intro x hx
      have hθ : ∀ j : Fin 5, -Real.pi < Real.pi / 2 * x j ∧ Real.pi / 2 * x j < Real.pi := fun j => by
        have hj := hx j trivial
        constructor <;> nlinarith [Real.pi_pos, hj.1, hj.2]
      refine ⟨fun j hneg => ?_, funext fun j => ?_⟩
      · have harg : Complex.arg (q x j : ℂ) = Real.pi / 2 * x j := by
          dsimp [q]; rw [Complex.exp_mul_I]
          exact Complex.arg_cos_add_sin_mul_I ⟨(hθ j).1, (hθ j).2.le⟩
        rw [hneg, Complex.arg_neg_one] at harg; linarith [(hθ j).2]
      · dsimp [invq, q]
        rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨(hθ j).1, (hθ j).2.le⟩]
        field_simp [Real.pi_ne_zero]
    have hF_cont : Continuous Ffun := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : ∀ j : Fin 5, (z j : ℂ) ≠ -1
      · let U₁ : Set X := {w : X | ∀ j : Fin 5, (w j : ℂ) ≠ -1}
        have hU₁_open : IsOpen U₁ := by
          have : U₁ = ⋂ j : Fin 5, (fun w : X => (w j : ℂ)) ⁻¹' {c : ℂ | c ≠ -1} := by ext w; simp [U₁]
          rw [this]; exact isOpen_iInter_of_finite fun j =>
            isOpen_ne.preimage (continuous_subtype_val.comp (continuous_apply j : Continuous fun w : X => w j))
        have hinv_contAt : ContinuousAt invq z := by
          refine continuousAt_pi.mpr fun j => ContinuousAt.mul continuousAt_const ?_
          have hslit : (z j : ℂ) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]
            by_cases him : (z j : ℂ).im = 0
            · left
              have hns : (z j : ℂ).re ^ 2 + (z j : ℂ).im ^ 2 = 1 := by
                have := Complex.normSq_eq_norm_sq (z j : ℂ)
                rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this; linarith
              rw [him, zero_pow two_ne_zero, add_zero] at hns
              rcases sq_eq_one_iff.mp hns with h1 | hm1
              · linarith
              · exfalso; exact hz j (Complex.ext hm1 (by simpa using him))
            · right; exact him
          exact (Complex.continuousAt_arg hslit).comp (f := fun w : X => (w j : ℂ))
            (continuous_subtype_val.comp (continuous_apply j : Continuous fun w : X => w j)).continuousAt
        have hev : Ffun =ᶠ[𝓝 z] fun w => ((φ (invq w) : ℝ) : ℂ) := by
          filter_upwards [hU₁_open.mem_nhds hz] with w hw
          have hw' : ∀ j : Fin 5, (w j : ℂ) ≠ -1 := hw
          dsimp [Ffun]; rw [if_pos hw']
        exact ((Complex.ofRealCLM.continuous.comp hφ_cd.continuous).continuousAt.comp hinv_contAt).congr hev.symm
      · let K : Set X := q '' tsupport φ
        have hK_closed : IsClosed K := (hφ_cs.image hq_cont).isClosed
        have hz_notK : z ∉ K := by rintro ⟨x, hx, rfl⟩; exact hz (hinv_q x (hsupp hx)).1
        have hev : Ffun =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_notK] with w hw
          dsimp [Ffun]
          split_ifs with h1
          · by_contra hne
            have hne' : φ (invq w) ≠ 0 := fun h0 => hne (by simp [h0])
            have hq_inv : q (invq w) = w := by
              ext j; dsimp [q, invq]
              have hdiv : Real.pi / 2 * (2 / Real.pi * Complex.arg (w j : ℂ)) = Complex.arg (w j : ℂ) := by
                field_simp [Real.pi_ne_zero]
              rw [hdiv]
              have h1w := Complex.norm_mul_exp_arg_mul_I (w j : ℂ)
              rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1w; exact h1w
            exact hw ⟨invq w, subset_tsupport φ hne', hq_inv⟩
          · rfl
        exact continuousAt_const.congr hev.symm
    have h0 := hF_orth ⟨Ffun, hF_cont⟩
    have hcongr : ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * Ffun (q x) =
        ∫ x in box5, (g : (Fin 5 → ℝ) → ℂ) x * ((φ x : ℝ) : ℂ) :=
      setIntegral_congr_fun box5_measurable fun x hx => by
        obtain ⟨h1, h2⟩ := hinv_q x hx; dsimp [Ffun]; rw [if_pos h1, h2]
    exact hcongr.symm.trans h0
  have hzero_comp : ∀ (L : ℂ →L[ℝ] ℝ), (fun x => L ((g : (Fin 5 → ℝ) → ℂ) x)) =ᵐ[μBox5] 0 := by
    intro L
    let fEN : EN 5 → ℝ := fun x => L ((g : (Fin 5 → ℝ) → ℂ) (toPi5 x))
    have hpre_box5 : toPi5 ⁻¹' box5 = boxEN (fun _ => -2) (fun _ => 2) := boxEN_preimage _ _
    have hf_int : IntegrableOn fEN (boxEN (fun _ => -2) (fun _ => 2)) volume := by
      have h1 : IntegrableOn (fun y => L ((g : (Fin 5 → ℝ) → ℂ) y)) box5 volume := L.integrable_comp hg_int
      have h2 := mp_toPi5.integrableOn_comp_preimage toPi5.measurableEmbedding (f := fun y => L ((g : (Fin 5 → ℝ) → ℂ) y))
        (s := box5)
      rw [hpre_box5] at h2
      exact h2.mpr h1
    have hae_EN : ∀ᵐ x ∂(volume.restrict (boxEN (fun _ => -2) (fun _ => 2))), fEN x = 0 := by
      refine ae_eq_zero_of_forall_prodTest_boxEN _ _ hf_int fun ψ hψ => ?_
      let φ : (Fin 5 → ℝ) → ℝ := fun y => ∏ j : Fin 5, ψ j (y j)
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
        contDiff_finset_prod' Finset.univ (fun j (y : Fin 5 → ℝ) => ψ j (y j)) fun j _ => (hψ j).1.comp (contDiff_apply ℝ ℝ j)
      have hφ_cs : HasCompactSupport φ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (hψ j).2.1)
          fun y hy j _ => subset_tsupport (ψ j) fun h0 =>
            (Function.mem_support.mp hy) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hφ_supp : tsupport φ ⊆ box5 :=
        (closure_minimal (s := Function.support φ) (t := Set.univ.pi fun j => tsupport (ψ j))
          (fun y hy j _ => subset_tsupport (ψ j) fun h0 =>
            (Function.mem_support.mp hy) (Finset.prod_eq_zero (Finset.mem_univ j) h0))
          (isClosed_set_pi fun j _ => isClosed_closure)).trans fun y hy j _ => (hψ j).2.2 (hy j trivial)
      have hC0 := hcomp_zero φ hφ_cd hφ_cs hφ_supp
      have hL0 := congrArg L hC0
      rw [map_zero] at hL0
      have hi_gφ : IntegrableOn (fun y => (g : (Fin 5 → ℝ) → ℂ) y * ((φ y : ℝ) : ℂ)) box5 volume := by
        obtain ⟨M, hM⟩ := hφ_cs.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
        refine (hg_int.norm.const_mul (max M 0)).mono'
          ((Lp.aestronglyMeasurable g).mul (Complex.ofRealCLM.continuous.comp hφ_cd.continuous).aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [norm_mul, Complex.norm_real, mul_comm]
        by_cases hy : y ∈ tsupport φ
        · exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
        · have h0 : φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
          rw [h0, norm_zero, zero_mul]; positivity
      rw [← L.integral_comp_comm hi_gφ] at hL0
      have hL_eq : ∀ y : Fin 5 → ℝ, L ((g : (Fin 5 → ℝ) → ℂ) y * ((φ y : ℝ) : ℂ)) =
          L ((g : (Fin 5 → ℝ) → ℂ) y) * φ y := fun y => by
        have : (g : (Fin 5 → ℝ) → ℂ) y * ((φ y : ℝ) : ℂ) = φ y • (g : (Fin 5 → ℝ) → ℂ) y := by
          rw [Complex.real_smul, mul_comm]
        rw [this, L.map_smul, smul_eq_mul, mul_comm]
      simp_rw [hL_eq] at hL0
      have hpull := mp_toPi5.setIntegral_preimage_emb toPi5.measurableEmbedding
        (fun y => L ((g : (Fin 5 → ℝ) → ℂ) y) * φ y) box5
      rw [hpre_box5] at hpull
      exact hpull.trans hL0
    rw [Filter.EventuallyEq, ae_restrict_iff' box5_measurable]
    rw [ae_restrict_iff' (boxEN_measurable _ _)] at hae_EN
    have := mp_toPi5.symm.quasiMeasurePreserving.ae hae_EN
    refine this.mono fun y hy hyb => ?_
    have hyEN : toPi5.symm y ∈ boxEN (fun _ => -2) (fun _ => 2) := fun j => hyb j trivial
    simpa [fEN] using hy hyEN
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μBox5).symm
  filter_upwards [hzero_comp Complex.reCLM, hzero_comp Complex.imCLM] with x hre him
  exact Complex.ext hre him

noncomputable def box5FourierBasis : HilbertBasis (Fin 5 → ℤ) ℂ L2Box5C :=
  HilbertBasis.mkOfOrthogonalEqBot fMode_orthonormal fMode_orthogonal_eq_bot

private lemma complex_re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E) : (@inner ℂ E _ w w).re = ‖w‖ ^ 2 := by
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) w

private lemma box5_hasSum_sq_norm_inner (w : L2Box5C) :
    HasSum (fun k : Fin 5 → ℤ => ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ^ 2) (‖w‖ ^ 2) := by
  have h1 : HasSum (fun k => @inner ℂ L2Box5C _ w (box5FourierBasis.repr w k • box5FourierBasis k))
      (@inner ℂ L2Box5C _ w w) :=
    (innerSL ℂ w).hasSum (box5FourierBasis.hasSum_repr w)
  have h2 := Complex.reCLM.hasSum h1
  rw [Complex.reCLM_apply, complex_re_inner_self_eq_norm_sq] at h2
  refine h2.congr_fun fun k => ?_
  rw [Complex.reCLM_apply, inner_smul_right, HilbertBasis.repr_apply_apply,
    ← inner_conj_symm (box5FourierBasis k) w, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, RCLike.norm_conj]

/-- Real-linear isometric embedding `extBox5C : L2B → L2Box5C` extending by `0` outside `B5` into `(-2, 2)⁵`. -/
lemma B5_subset_box5 : toPi5 '' B5 ⊆ box5 := by
  rintro y ⟨x, hx, rfl⟩ j _
  have hle := abs_coord_le_norm x j
  rw [B5, Metric.mem_ball, dist_zero_right] at hx
  have habs : |x j| < 1 := lt_of_le_of_lt hle hx
  rw [abs_lt] at habs
  change -2 < x j ∧ x j < 2
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

noncomputable def extBox5CFun (u : L2B) : (Fin 5 → ℝ) → ℂ :=
  (B5.indicator (fun x : EN 5 => ((u : EN 5 → ℝ) x : ℂ))) ∘ toPi5.symm

lemma extBox5C_memLp (u : L2B) : MemLp (extBox5CFun u) 2 μBox5 := by
  have h1 : MemLp (B5.indicator (fun x : EN 5 => ((u : EN 5 → ℝ) x : ℂ))) 2 volume := by
    rw [memLp_indicator_iff_restrict B5_measurable]
    exact Complex.ofRealCLM.comp_memLp u
  exact (h1.comp_measurePreserving mp_toPi5.symm).restrict box5

noncomputable def extBox5C (u : L2B) : L2Box5C :=
  (extBox5C_memLp u).toLp (extBox5CFun u)

lemma extBox5C_coeFn (u : L2B) :
    (extBox5C u : (Fin 5 → ℝ) → ℂ) =ᵐ[μBox5] extBox5CFun u :=
  (extBox5C_memLp u).coeFn_toLp

lemma extBox5C_norm_eq (u : L2B) : ‖extBox5C u‖ = ‖u‖ := by
  have hsq : ‖extBox5C u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← complex_re_inner_self_eq_norm_sq (extBox5C u), L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (extBox5C u) (extBox5C u)),
      l2_norm_sq_eq_integral u]
    have hae : (fun y => Complex.reCLM (@inner ℂ ℂ _ ((extBox5C u : (Fin 5 → ℝ) → ℂ) y)
        ((extBox5C u : (Fin 5 → ℝ) → ℂ) y))) =ᵐ[μBox5]
        fun y => (B5.indicator (fun x : EN 5 => ((u : EN 5 → ℝ) x) ^ 2)) (toPi5.symm y) := by
      filter_upwards [extBox5C_coeFn u] with y hy
      rw [hy]; unfold extBox5CFun; dsimp only [Function.comp_apply]
      by_cases hmem : toPi5.symm y ∈ B5
      · simp [Set.indicator_of_mem hmem, sq]
      · simp [Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hae]
    have hcomp := mp_toPi5.symm.setIntegral_preimage_emb toPi5.symm.measurableEmbedding
      (B5.indicator (fun x : EN 5 => ((u : EN 5 → ℝ) x) ^ 2)) (toPi5 ⁻¹' box5)
    have hpre_eq : toPi5.symm ⁻¹' (toPi5 ⁻¹' box5) = box5 := by ext y; simp
    rw [hpre_eq] at hcomp
    rw [hcomp, integral_indicator B5_measurable, Measure.restrict_restrict B5_measurable]
    have hsub : B5 ⊆ toPi5 ⁻¹' box5 := fun x hx => B5_subset_box5 ⟨x, hx, rfl⟩
    rw [Set.inter_eq_left.mpr hsub]
  nlinarith [norm_nonneg (extBox5C u), norm_nonneg u]

lemma extBox5C_sub (u v : L2B) : extBox5C (u - v) = extBox5C u - extBox5C v := by
  apply Lp.ext
  have hsub_ae : ∀ᵐ y ∂μBox5, toPi5.symm y ∈ B5 →
      ((u - v : L2B) : EN 5 → ℝ) (toPi5.symm y) = (u : EN 5 → ℝ) (toPi5.symm y) - (v : EN 5 → ℝ) (toPi5.symm y) := by
    have h1 := (ae_restrict_iff' B5_measurable).mp (Lp.coeFn_sub u v)
    have h2 := mp_toPi5.symm.quasiMeasurePreserving.ae h1
    exact ae_restrict_of_ae (s := box5) (h2.mono fun y hy hmem => by simpa [Pi.sub_apply] using hy hmem)
  filter_upwards [extBox5C_coeFn (u - v), Lp.coeFn_sub (extBox5C u) (extBox5C v),
    extBox5C_coeFn u, extBox5C_coeFn v, hsub_ae] with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4]
  unfold extBox5CFun; dsimp only [Function.comp_apply]
  by_cases hmem : toPi5.symm y ∈ B5
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, h5 hmem,
      Complex.ofReal_sub]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, sub_zero]

lemma extBox5C_dist_eq (u v : L2B) : dist (extBox5C u) (extBox5C v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← extBox5C_sub, extBox5C_norm_eq]

/-- Key Fourier-derivative identity for EVERY `u ∈ H₀¹(B5)`! -/
lemma extBox5C_fourier_ibp (u : H01B) (j : Fin 5) (k : Fin 5 → ℤ) :
    (Complex.I * (((Real.pi / 2) * (k j : ℝ) : ℝ) : ℂ)) *
      @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C u.val) =
    @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j)) := by
  -- First prove for test functions `φ ∈ C_c^∞(B5)`, then pass to the `H¹` limit!
  have htest : ∀ φ : EN 5 → ℝ, IsTestFunOn B5 φ →
      ∀ (φL gL : L2B), (φL : EN 5 → ℝ) =ᵐ[μB] φ → (gL : EN 5 → ℝ) =ᵐ[μB] pderiv j φ →
      (Complex.I * (((Real.pi / 2) * (k j : ℝ) : ℝ) : ℂ)) *
        @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C φL) =
      @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C gL) := by
    intro φ hφ φL gL hφ_ae hg_ae
    have hb_eq : box5FourierBasis k = fMode k :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot fMode_orthonormal fMode_orthogonal_eq_bot) k
    rw [hb_eq, L2.inner_def, L2.inner_def]
    let ekc : EN 5 → ℂ := fun x => star (fModeFun k (toPi5 x))
    have hL_eq : @inner ℂ L2Box5C _ (fMode k) (extBox5C φL) =
        ∫ x : EN 5, ((φ x : ℝ) : ℂ) * ekc x := by
      rw [L2.inner_def]
      have hae : (fun y => @inner ℂ ℂ _ ((fMode k : (Fin 5 → ℝ) → ℂ) y) ((extBox5C φL : (Fin 5 → ℝ) → ℂ) y)) =ᵐ[μBox5]
          fun y => ((φ (toPi5.symm y) : ℝ) : ℂ) * ekc (toPi5.symm y) := by
        have h1 := ae_restrict_of_ae (s := box5) (mp_toPi5.symm.quasiMeasurePreserving.ae ((ae_restrict_iff' B5_measurable).mp hφ_ae))
        filter_upwards [fMode_coeFn k, extBox5C_coeFn φL, h1] with y hfk hφy hφ_eq
        rw [hfk, hφy]; unfold extBox5CFun; dsimp only [Function.comp_apply]
        by_cases hmem : toPi5.symm y ∈ B5
        · simp only [Set.indicator_of_mem hmem, RCLike.inner_apply, hφ_eq hmem, ekc,
            MeasurableEquiv.apply_symm_apply, Complex.star_def]
        · have hφ0 : φ (toPi5.symm y) = 0 := by by_contra hne; exact hmem (hφ.2.2 (subset_tsupport φ hne))
          simp [Set.indicator_of_notMem hmem, hφ0]
      rw [integral_congr_ae hae]
      have hpull := mp_toPi5.symm.setIntegral_preimage_emb toPi5.symm.measurableEmbedding
        (fun x => ((φ x : ℝ) : ℂ) * ekc x) (toPi5 ⁻¹' box5)
      have hpre : toPi5.symm ⁻¹' (toPi5 ⁻¹' box5) = box5 := by ext y; simp
      rw [hpre] at hpull
      rw [hpull]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hφ0 : φ x = 0 := by
          by_contra hne; exact hx (B5_subset_box5 ⟨x, hφ.2.2 (subset_tsupport φ hne), rfl⟩)
        simp [hφ0]
    have hR_eq : @inner ℂ L2Box5C _ (fMode k) (extBox5C gL) =
        ∫ x : EN 5, ((pderiv j φ x : ℝ) : ℂ) * ekc x := by
      rw [L2.inner_def]
      have hae : (fun y => @inner ℂ ℂ _ ((fMode k : (Fin 5 → ℝ) → ℂ) y) ((extBox5C gL : (Fin 5 → ℝ) → ℂ) y)) =ᵐ[μBox5]
          fun y => ((pderiv j φ (toPi5.symm y) : ℝ) : ℂ) * ekc (toPi5.symm y) := by
        have h1 := ae_restrict_of_ae (s := box5) (mp_toPi5.symm.quasiMeasurePreserving.ae ((ae_restrict_iff' B5_measurable).mp hg_ae))
        filter_upwards [fMode_coeFn k, extBox5C_coeFn gL, h1] with y hfk hgy hg_eq
        rw [hfk, hgy]; unfold extBox5CFun; dsimp only [Function.comp_apply]
        by_cases hmem : toPi5.symm y ∈ B5
        · simp only [Set.indicator_of_mem hmem, RCLike.inner_apply, hg_eq hmem, ekc,
            MeasurableEquiv.apply_symm_apply, Complex.star_def]
        · have hg0 : pderiv j φ (toPi5.symm y) = 0 := by
            by_contra hne; exact hmem (hφ.2.2 (tsupport_pderiv_subset j (subset_tsupport _ hne)))
          simp [Set.indicator_of_notMem hmem, hg0]
      rw [integral_congr_ae hae]
      have hpull := mp_toPi5.symm.setIntegral_preimage_emb toPi5.symm.measurableEmbedding
        (fun x => ((pderiv j φ x : ℝ) : ℂ) * ekc x) (toPi5 ⁻¹' box5)
      have hpre : toPi5.symm ⁻¹' (toPi5 ⁻¹' box5) = box5 := by ext y; simp
      rw [hpre] at hpull
      rw [hpull]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hg0 : pderiv j φ x = 0 := by
          by_contra hne; exact hx (B5_subset_box5 ⟨x, hφ.2.2 (tsupport_pderiv_subset j (subset_tsupport _ hne)), rfl⟩)
        simp [hg0]
    rw [← L2.inner_def, ← L2.inner_def, hL_eq, hR_eq]
    -- Apply real/imag parts to `ibp_compact`!
    let ω : ℝ := (Real.pi / 2) * (k j : ℝ)
    have hekc_deriv : ∀ x : EN 5,
        HasDerivAt (fun s : ℝ => ekc (x + s • EuclideanSpace.single j 1))
          (-(Complex.I * (ω : ℂ)) * ekc x) 0 := by
      intro x
      have hsum : ∀ s : ℝ, (∑ i : Fin 5, (k i : ℝ) * (x + s • EuclideanSpace.single j (1 : ℝ)) i) =
          (∑ i : Fin 5, (k i : ℝ) * x i) + (k j : ℝ) * s := fun s => by
        have hpt : ∀ i : Fin 5, (k i : ℝ) * (x + s • EuclideanSpace.single j (1 : ℝ)) i =
            (k i : ℝ) * x i + (k i : ℝ) * (s * (EuclideanSpace.single j (1 : ℝ) : EN 5) i) := fun i => by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      let c₀ : ℝ := (Real.pi / 2) * ∑ i : Fin 5, (k i : ℝ) * x i
      have hekc_eq : ∀ s : ℝ, ekc (x + s • EuclideanSpace.single j 1) =
          (((32 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (((c₀ + ω * s : ℝ) : ℂ))) := fun s => by
        have harg : (Real.pi / 2) * ∑ i : Fin 5, (k i : ℝ) * toPi5 (x + s • EuclideanSpace.single j (1 : ℝ)) i =
            c₀ + ω * s := by
          change (Real.pi / 2) * ∑ i : Fin 5, (k i : ℝ) * (x + s • EuclideanSpace.single j (1 : ℝ)) i = _
          rw [hsum s]; dsimp [c₀, ω]; ring
        dsimp [ekc, fModeFun]
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
        rw [harg]
      have hd_arg : HasDerivAt (fun s : ℝ => -Complex.I * (((c₀ + ω * s : ℝ) : ℂ))) (-Complex.I * (ω : ℂ)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => c₀ + ω * s) ω 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).const_add c₀
        simpa using hlin.ofReal_comp.const_mul (-Complex.I)
      have hd := (hd_arg.cexp).const_mul (((32 : ℝ)⁻¹ : ℝ) : ℂ)
      simp only [mul_zero, add_zero] at hd
      have hval0 : ekc x = (((32 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (c₀ : ℂ)) := by
        simpa using hekc_eq 0
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall hekc_eq)).congr_deriv ?_
      rw [hval0]; ring
    have hekc_cont : Continuous ekc := by
      dsimp [ekc, fModeFun, toPi5]; fun_prop
    have hi_re_im : ∀ (F : EN 5 → ℂ), Continuous F → HasCompactSupport F → Integrable F volume :=
      fun F hFc hFcs => hFc.integrable_of_hasCompactSupport hFcs
    have hiL : Integrable (fun x => ((φ x : ℝ) : ℂ) * ekc x) volume :=
      hi_re_im _ ((Complex.ofRealCLM.continuous.comp hφ.1.continuous).mul hekc_cont)
        (hφ.2.1.comp_left Complex.ofReal_zero).mul_right
    have hiR : Integrable (fun x => ((pderiv j φ x : ℝ) : ℂ) * ekc x) volume :=
      hi_re_im _ ((Complex.ofRealCLM.continuous.comp (contDiff_pderiv hφ.1 j).continuous).mul hekc_cont)
        ((hasCompactSupport_pderiv hφ.2.1 j).comp_left Complex.ofReal_zero).mul_right
    -- Compare `.re` and `.im` using `ibp_compact`!
    have hre_d : ∀ x : EN 5, HasDerivAt (fun s : ℝ => (ekc (x + s • EuclideanSpace.single j 1)).re)
        (ω * (ekc x).im) 0 := fun x => by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hekc_deriv x)
      refine h.congr_deriv ?_
      simp [Complex.mul_re]
    have him_d : ∀ x : EN 5, HasDerivAt (fun s : ℝ => (ekc (x + s • EuclideanSpace.single j 1)).im)
        (-ω * (ekc x).re) 0 := fun x => by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hekc_deriv x)
      refine h.congr_deriv ?_
      simp [Complex.mul_im]
    have hibp_re := ibp_compact j hφ.1 hφ.2.1 (Complex.continuous_re.comp hekc_cont).continuousOn
      ((continuous_const.mul (Complex.continuous_im.comp hekc_cont))).continuousOn (fun x _ => hre_d x)
    have hibp_im := ibp_compact j hφ.1 hφ.2.1 (Complex.continuous_im.comp hekc_cont).continuousOn
      ((continuous_const.mul (Complex.continuous_re.comp hekc_cont))).continuousOn (fun x _ => him_d x)
    apply Complex.ext
    · rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      simp only [zero_mul, one_mul, sub_zero, zero_sub, zero_add]
      rw [show (∫ x : EN 5, ((φ x : ℝ) : ℂ) * ekc x).im = Complex.imCLM (∫ x : EN 5, ((φ x : ℝ) : ℂ) * ekc x) from rfl,
        ← Complex.imCLM.integral_comp_comm hiL,
        show (∫ x : EN 5, ((pderiv j φ x : ℝ) : ℂ) * ekc x).re = Complex.reCLM (∫ x : EN 5, ((pderiv j φ x : ℝ) : ℂ) * ekc x) from rfl,
        ← Complex.reCLM.integral_comp_comm hiR]
      simp only [Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
      have h1 : ∫ x : EN 5, ((fun _ : EN 5 => ω) * (Complex.im ∘ ekc)) x * φ x =
          ω * ∫ x : EN 5, φ x * (ekc x).im := by
        rw [← integral_const_mul]; congr 1; ext x; simp only [Pi.mul_apply, Function.comp_apply]; ring
      have h2 : ∫ x : EN 5, (Complex.re ∘ ekc) x * pderiv j φ x =
          ∫ x : EN 5, pderiv j φ x * (ekc x).re := by
        congr 1; ext x; simp only [Function.comp_apply]; ring
      change -(ω * ∫ x : EN 5, φ x * (ekc x).im) = ∫ x : EN 5, pderiv j φ x * (ekc x).re
      linarith [hibp_re, h1, h2]
    · rw [Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      simp only [zero_mul, one_mul, sub_zero, zero_add]
      rw [show (∫ x : EN 5, ((φ x : ℝ) : ℂ) * ekc x).re = Complex.reCLM (∫ x : EN 5, ((φ x : ℝ) : ℂ) * ekc x) from rfl,
        ← Complex.reCLM.integral_comp_comm hiL,
        show (∫ x : EN 5, ((pderiv j φ x : ℝ) : ℂ) * ekc x).im = Complex.imCLM (∫ x : EN 5, ((pderiv j φ x : ℝ) : ℂ) * ekc x) from rfl,
        ← Complex.imCLM.integral_comp_comm hiR]
      simp only [Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
      have h1 : ∫ x : EN 5, ((fun _ : EN 5 => -ω) * (Complex.re ∘ ekc)) x * φ x =
          -ω * ∫ x : EN 5, φ x * (ekc x).re := by
        rw [← integral_const_mul]; congr 1; ext x; simp only [Pi.mul_apply, Function.comp_apply]; ring
      have h2 : ∫ x : EN 5, (Complex.im ∘ ekc) x * pderiv j φ x =
          ∫ x : EN 5, pderiv j φ x * (ekc x).im := by
        congr 1; ext x; simp only [Function.comp_apply]; ring
      change ω * ∫ x : EN 5, φ x * (ekc x).re = ∫ x : EN 5, pderiv j φ x * (ekc x).im
      linarith [hibp_im, h1, h2]
  -- Now approximate `u ∈ H01B` by test functions `φ ∈ C_c^∞(B5)`!
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  obtain ⟨g, hg, ha⟩ := u.mem
  have hg_eq : g = weakGrad B5 u.val := (weakGrad_eq_of_hasWeakGradOn hg).symm
  let c : ℂ := Complex.I * (((Real.pi / 2) * (k j : ℝ) : ℝ) : ℂ)
  let C : ℝ := ‖c‖ + 2
  have hC : 0 < C := by positivity
  obtain ⟨φ, hφ, hε'⟩ := ha (ε / C) (div_pos hε hC)
  obtain ⟨φL, gφL, hφ_ae, hgφ_ae, _, _⟩ := testFun_mem_inH01 hφ
  have h1 := htest φ hφ φL (gφL j) hφ_ae (hgφ_ae j)
  have hu_lt : ‖u.val - φL‖ < ε / C := by
    have hsq : ‖u.val - φL‖ ^ 2 ≤ (∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2) +
        ∑ i : Fin 5, (∫ x in B5, ((g i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) := by
      have hL : ‖u.val - φL‖ ^ 2 = ∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u.val φL, hφ_ae] with x hs hφx; rw [hs, Pi.sub_apply, hφx]
      rw [hL]
      have hnn : 0 ≤ ∑ i : Fin 5, ∫ x in B5, ((g i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 :=
        Finset.sum_nonneg fun i _ => integral_nonneg (μ := μB) fun x => sq_nonneg _
      linarith
    nlinarith [norm_nonneg (u.val - φL), div_pos hε hC]
  have hg_lt : ‖weakGrad B5 u.val j - gφL j‖ < ε / C := by
    have hsq : ‖weakGrad B5 u.val j - gφL j‖ ^ 2 ≤ (∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2) +
        ∑ i : Fin 5, (∫ x in B5, ((g i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) := by
      have hL : ‖weakGrad B5 u.val j - gφL j‖ ^ 2 =
          ∫ x in B5, ((g j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 := by
        rw [← hg_eq, l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (g j) (gφL j), hgφ_ae j] with x hs hgx; rw [hs, Pi.sub_apply, hgx]; rfl
      rw [hL]
      have hsingle := Finset.single_le_sum (f := fun i : Fin 5 => ∫ x in B5, ((g i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
        (fun i _ => integral_nonneg (μ := μB) fun x => sq_nonneg _) (Finset.mem_univ j)
      have hu_nn : 0 ≤ ∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 :=
        integral_nonneg (μ := μB) fun x => sq_nonneg _
      linarith
    nlinarith [norm_nonneg (weakGrad B5 u.val j - gφL j), div_pos hε hC]
  have hsub_eq : c * @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C u.val) -
      @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j)) =
      c * @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (u.val - φL)) -
      @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j - gφL j)) := by
    rw [extBox5C_sub, extBox5C_sub, inner_sub_right, inner_sub_right]
    change c * _ - _ = c * (_ - _) - (_ - _)
    linear_combination h1
  rw [hsub_eq]
  have hb1 : ‖box5FourierBasis k‖ = 1 := box5FourierBasis.orthonormal.1 k
  calc ‖c * @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (u.val - φL)) -
          @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j - gφL j))‖
      ≤ ‖c * @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (u.val - φL))‖ +
        ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j - gφL j))‖ := norm_sub_le _ _
    _ ≤ ‖c‖ * (‖box5FourierBasis k‖ * ‖extBox5C (u.val - φL)‖) +
        ‖box5FourierBasis k‖ * ‖extBox5C (weakGrad B5 u.val j - gφL j)‖ := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)) (norm_inner_le_norm _ _)
    _ = ‖c‖ * ‖u.val - φL‖ + ‖weakGrad B5 u.val j - gφL j‖ := by
        rw [hb1, one_mul, one_mul, extBox5C_norm_eq, extBox5C_norm_eq]
    _ ≤ ‖c‖ * (ε / C) + (ε / C) :=
        add_le_add (mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg _)) hg_lt.le
    _ ≤ C * (ε / C) := by
        have : ‖c‖ * (ε / C) + ε / C = (‖c‖ + 1) * (ε / C) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (div_pos hε hC).le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Compactness of `resolventR`: `resolventR '' closedBall 0 1` is totally bounded in `L2B`. -/
lemma resolventR_totallyBounded : TotallyBounded (resolventR '' Metric.closedBall 0 1) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (16 / (Real.pi * ε))
  let K : ℕ := max K0 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hK_bd : (2 / (Real.pi * (K : ℝ))) ^ 2 ≤ (ε / 4) ^ 2 := by
    have h1 : 16 / (Real.pi * ε) < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
    have h2 : 2 / (Real.pi * (K : ℝ)) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * (K : ℝ))]
      have h3 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < Real.pi * ε)
      have hL : 16 / (Real.pi * ε) * (Real.pi * ε) = 16 := div_mul_cancel₀ 16 (by positivity)
      linarith
    exact sq_le_sq' (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < Real.pi * (K : ℝ))]) h2
  let SK : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ : Fin 5 => Finset.Icc (-(K : ℤ)) (K : ℤ)
  let V_fin : Submodule ℂ L2Box5C := Submodule.span ℂ (box5FourierBasis '' (SK : Set (Fin 5 → ℤ)))
  have hV_fd : FiniteDimensional ℂ V_fin := FiniteDimensional.span_of_finite ℂ ((SK.finite_toSet).image _)
  have happrox : ∀ f ∈ Metric.closedBall (0 : L2B) 1,
      ∃ y ∈ Subtype.val '' Metric.closedBall (0 : V_fin) 1, ‖extBox5C (resolventR f) - y‖ ≤ ε / 4 := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    let u : H01B := resolventH01 f
    have hu_H1 : ‖u‖ ^ 2 ≤ 1 := by
      have := (resolventH01_norm_le f).trans hf
      nlinarith [norm_nonneg u]
    have hgrad_le : ∑ j : Fin 5, ‖extBox5C (weakGrad B5 u.val j)‖ ^ 2 ≤ 1 := by
      simp_rw [extBox5C_norm_eq]
      rw [H01B.norm_sq_eq] at hu_H1
      linarith [sq_nonneg ‖u.val‖]
    let w : L2Box5C := extBox5C u.val
    let Pw : L2Box5C := ∑ k ∈ SK, (@inner ℂ L2Box5C _ (box5FourierBasis k) w) • box5FourierBasis k
    have hPw_mem : Pw ∈ V_fin :=
      Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hPw_norm : ‖Pw‖ ≤ 1 := by
      have hsq : ‖Pw‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have hparseval := box5_hasSum_sq_norm_inner w
        have hPw_s : ‖Pw‖ ^ 2 = ∑ k ∈ SK, ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ^ 2 := by
          rw [← complex_re_inner_self_eq_norm_sq Pw]
          dsimp [Pw]
          rw [sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp box5FourierBasis.orthonormal]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Complex.re_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos hk, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hPw_s]
        exact sum_le_hasSum SK (fun _ _ => sq_nonneg _) hparseval
      have hw1 : ‖w‖ ≤ 1 := by rw [show ‖w‖ = ‖u.val‖ from extBox5C_norm_eq u.val]; exact (H01B.val_norm_le u).trans ((resolventH01_norm_le f).trans hf)
      nlinarith [norm_nonneg Pw, norm_nonneg w]
    have herr : ‖w - Pw‖ ≤ ε / 4 := by
      have hPw_in : ∀ k : Fin 5 → ℤ,
          @inner ℂ L2Box5C _ (box5FourierBasis k) (w - Pw) =
            if k ∈ SK then 0 else @inner ℂ L2Box5C _ (box5FourierBasis k) w := fun k => by
        rw [inner_sub_right]
        have hsum : @inner ℂ L2Box5C _ (box5FourierBasis k) Pw =
            if k ∈ SK then @inner ℂ L2Box5C _ (box5FourierBasis k) w else 0 := by
          dsimp [Pw]; rw [inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.mp box5FourierBasis.orthonormal, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
        rw [hsum]; split_ifs <;> simp
      have herr_sum : HasSum (fun k : Fin 5 → ℤ => if k ∈ SK then (0 : ℝ) else ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ^ 2)
          (‖w - Pw‖ ^ 2) :=
        (box5_hasSum_sq_norm_inner (w - Pw)).congr_fun fun k => by rw [hPw_in k]; split_ifs <;> simp
      have hsum_gj : HasSum (fun k : Fin 5 → ℤ => (2 / (Real.pi * (K : ℝ))) ^ 2 *
          ∑ j : Fin 5, ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j))‖ ^ 2)
          ((2 / (Real.pi * (K : ℝ))) ^ 2 * ∑ j : Fin 5, ‖extBox5C (weakGrad B5 u.val j)‖ ^ 2) :=
        (hasSum_sum fun j _ => box5_hasSum_sq_norm_inner (extBox5C (weakGrad B5 u.val j))).mul_left _
      have hpt : ∀ k : Fin 5 → ℤ,
          (if k ∈ SK then (0 : ℝ) else ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ^ 2) ≤
          (2 / (Real.pi * (K : ℝ))) ^ 2 *
            ∑ j : Fin 5, ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j))‖ ^ 2 := by
        intro k
        by_cases hk : k ∈ SK
        · rw [if_pos hk]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · rw [if_neg hk]
          have hex : ∃ j : Fin 5, (K : ℤ) < |k j| := by
            by_contra hall; push Not at hall; apply hk
            simp only [SK, Fintype.mem_piFinset, Finset.mem_Icc]; intro j; exact abs_le.mp (hall j)
          obtain ⟨j₀, hj₀⟩ := hex
          have hkj_ge : (K : ℝ) ≤ |(k j₀ : ℝ)| := by have : (K : ℤ) ≤ |k j₀| := hj₀.le; exact_mod_cast this
          have h1 := congrArg norm (extBox5C_fourier_ibp u j₀ k)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)] at h1
          have h2 : (Real.pi / 2 * (K : ℝ)) * ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ≤
              ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j₀))‖ := by
            rw [← h1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkj_ge (div_nonneg Real.pi_pos.le two_pos.le)) (norm_nonneg _)
          have h3 : ‖@inner ℂ L2Box5C _ (box5FourierBasis k) w‖ ≤
              (2 / (Real.pi * (K : ℝ))) * ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j₀))‖ := by
            have hpos : 0 < Real.pi / 2 * (K : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
            have hinv : (Real.pi / 2 * (K : ℝ))⁻¹ = 2 / (Real.pi * (K : ℝ)) := by
              field_simp [Real.pi_ne_zero, hK_pos.ne']
            rwa [hinv] at hmul
          have hsq := sq_le_sq' (by linarith [norm_nonneg (@inner ℂ L2Box5C _ (box5FourierBasis k) w)]) h3
          rw [mul_pow] at hsq
          have hjle := Finset.single_le_sum
            (f := fun j : Fin 5 => ‖@inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C (weakGrad B5 u.val j))‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
          exact hsq.trans (mul_le_mul_of_nonneg_left hjle (sq_nonneg _))
      have hsq_err : ‖w - Pw‖ ^ 2 ≤ (ε / 4) ^ 2 :=
        (hasSum_le hpt herr_sum hsum_gj).trans
          ((mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg _)).trans (by simpa using hK_bd))
      nlinarith [norm_nonneg (w - Pw)]
    exact ⟨Pw, ⟨⟨Pw, hPw_mem⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hPw_norm, rfl⟩, herr⟩
  -- Pull back a finite `ε/4`-net of `closedBall (0 : V_fin) 1` to `L2B` via `extBox5C_dist_eq`!
  have htb : TotallyBounded (Subtype.val '' Metric.closedBall (0 : V_fin) 1) :=
    ((isCompact_closedBall (0 : V_fin) 1).image continuous_subtype_val).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp htb) (ε / 4) (by linarith)
  classical
  let A : Set L2B := resolventR '' Metric.closedBall 0 1
  let good : Set L2Box5C := {c ∈ t | ∃ a ∈ A, dist (extBox5C a) c < ε / 2}
  have hgood_fin : good.Finite := ht_fin.subset fun _ hc => hc.1
  let pick : L2Box5C → L2B := fun c => if h : ∃ a ∈ A, dist (extBox5C a) c < ε / 2 then h.choose else 0
  refine ⟨pick '' good, hgood_fin.image pick, fun a ha => ?_⟩
  rcases ha with ⟨f, hf, rfl⟩
  obtain ⟨y, hy_ball, hy_err⟩ := happrox f hf
  have hcov := ht_cov hy_ball
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
  obtain ⟨c, hc_t, hc_dist⟩ := hcov
  have hdist_fc : dist (extBox5C (resolventR f)) c < ε / 2 := by
    calc dist (extBox5C (resolventR f)) c ≤ dist (extBox5C (resolventR f)) y + dist y c := dist_triangle _ _ _
      _ = ‖extBox5C (resolventR f) - y‖ + dist y c := by rw [dist_eq_norm]
      _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hy_err hc_dist
      _ = ε / 2 := by ring
  have hex_c : ∃ a ∈ A, dist (extBox5C a) c < ε / 2 := ⟨resolventR f, ⟨f, hf, rfl⟩, hdist_fc⟩
  have hc_good : c ∈ good := ⟨hc_t, hex_c⟩
  simp only [Set.mem_iUnion, Metric.mem_ball]
  refine ⟨pick c, ⟨c, hc_good, rfl⟩, ?_⟩
  rw [← extBox5C_dist_eq]
  have hpick_spec : dist (extBox5C (pick c)) c < ε / 2 := by
    dsimp [pick]; rw [dif_pos hex_c]; exact hex_c.choose_spec.2
  calc dist (extBox5C (resolventR f)) (extBox5C (pick c))
      ≤ dist (extBox5C (resolventR f)) c + dist c (extBox5C (pick c)) := dist_triangle _ _ _
    _ = dist (extBox5C (resolventR f)) c + dist (extBox5C (pick c)) c := by rw [dist_comm c]
    _ < ε / 2 + ε / 2 := add_lt_add hdist_fc hpick_spec
    _ = ε := by ring

/-- Every nonzero `u ∈ H₀¹(B5)` has strictly positive Dirichlet energy `dirichletInner B5 u u > 0`. -/
lemma dirichletInner_pos_of_ne_zero (u : H01B) (hu : u.val ≠ 0) :
    0 < dirichletInner B5 u.val u.val := by
  have hnn : 0 ≤ dirichletInner B5 u.val u.val := by
    rw [dirichletInner]; exact Finset.sum_nonneg fun j _ => real_inner_self_nonneg
  refine lt_of_le_of_ne hnn fun h0 => hu ?_
  have hgrad0 : ∀ j : Fin 5, weakGrad B5 u.val j = 0 := by
    intro j
    have hsq0 : ‖weakGrad B5 u.val j‖ ^ 2 = 0 := by
      have hsum0 : ∑ i : Fin 5, ‖weakGrad B5 u.val i‖ ^ 2 = 0 := by
        rw [dirichletInner] at h0
        have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => real_inner_self_eq_norm_sq (weakGrad B5 u.val i)
        linarith
      exact le_antisymm (hsum0 ▸ Finset.single_le_sum (f := fun i : Fin 5 => ‖weakGrad B5 u.val i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  -- All nonzero Fourier modes of `extBox5C u.val` vanish, so `extBox5C u.val` is constant a.e. on `(-2, 2)⁵`!
  have hmode0 : ∀ k : Fin 5 → ℤ, k ≠ 0 → @inner ℂ L2Box5C _ (box5FourierBasis k) (extBox5C u.val) = 0 := by
    intro k hk
    have hex : ∃ j : Fin 5, k j ≠ 0 := by by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hibp := extBox5C_fourier_ibp u j k
    have hg0 : extBox5C (weakGrad B5 u.val j) = 0 := by
      rw [hgrad0 j]; apply Lp.ext
      have h0_ae : extBox5CFun 0 =ᵐ[μBox5] (0 : (Fin 5 → ℝ) → ℂ) := by
        have h1 := ae_restrict_of_ae (s := box5) (mp_toPi5.symm.quasiMeasurePreserving.ae ((ae_restrict_iff' B5_measurable).mp (Lp.coeFn_zero ℝ 2 μB)))
        filter_upwards [h1] with y hy
        unfold extBox5CFun; dsimp only [Function.comp_apply]
        by_cases hmem : toPi5.symm y ∈ B5
        · rw [Set.indicator_of_mem hmem, hy hmem, Pi.zero_apply, Complex.ofReal_zero]; rfl
        · rw [Set.indicator_of_notMem hmem]; rfl
      exact (extBox5C_coeFn 0).trans (h0_ae.trans (Lp.coeFn_zero ℂ 2 μBox5).symm)
    rw [hg0, inner_zero_right] at hibp
    have hc_ne : Complex.I * (((Real.pi / 2) * (k j : ℝ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hj)))
    exact (mul_eq_zero.mp hibp).resolve_left hc_ne
  -- Therefore `extBox5C u.val = c₀ • box5FourierBasis 0`!
  let c₀ : ℂ := @inner ℂ L2Box5C _ (box5FourierBasis 0) (extBox5C u.val)
  have heq_c0 : extBox5C u.val = c₀ • box5FourierBasis 0 := by
    have hsum := box5FourierBasis.hasSum_repr (extBox5C u.val)
    have hfin : HasSum (fun k : Fin 5 → ℤ => box5FourierBasis.repr (extBox5C u.val) k • box5FourierBasis k)
        (c₀ • box5FourierBasis 0) := by
      refine hasSum_ite_eq (0 : Fin 5 → ℤ) (c₀ • box5FourierBasis 0) |>.congr_fun fun k => ?_
      rw [HilbertBasis.repr_apply_apply]
      by_cases hk : k = 0
      · subst hk; simp [c₀]
      · rw [if_neg hk, hmode0 k hk, zero_smul]
    exact hsum.unique hfin
  -- On the cube `(1, 2)⁵ ⊆ box5 \ (toPi5 '' B5)` (of measure `1 > 0`), `extBox5C u.val = 0`, forcing `c₀ = 0`!
  let Qout : Set (Fin 5 → ℝ) := Set.univ.pi fun _ : Fin 5 => Set.Ioo (1 : ℝ) 2
  have hQ_sub : Qout ⊆ box5 := fun y hy j _ => ⟨by linarith [(hy j trivial).1], (hy j trivial).2⟩
  have hQ_meas : MeasurableSet Qout := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQ_pos : 0 < volume Qout := by
    have hvol : volume Qout = 1 := by
      change (Measure.pi fun _ : Fin 5 => (volume : Measure ℝ)) Qout = 1
      rw [Measure.pi_pi]; simp [Real.volume_Ioo]; norm_num
    rw [hvol]; exact zero_lt_one
  have hc0_zero : c₀ = 0 := by
    have hb0 : box5FourierBasis 0 = fMode 0 :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot fMode_orthonormal fMode_orthogonal_eq_bot) 0
    have hae : (fun y => (extBox5C u.val : (Fin 5 → ℝ) → ℂ) y) =ᵐ[μBox5]
        fun _ => c₀ * (((32 : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hsm := Lp.coeFn_smul c₀ (box5FourierBasis 0)
      rw [← heq_c0] at hsm
      rw [hb0] at hsm
      filter_upwards [hsm, fMode_coeFn 0] with y h1 h2
      rw [h1, Pi.smul_apply, h2]; unfold fModeFun; simp
    have hae_out : ∀ᵐ y ∂μBox5, y ∈ Qout → c₀ * (((32 : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by
      filter_upwards [hae, extBox5C_coeFn u.val] with y h1 h2 hyQ
      have hnotB : toPi5.symm y ∉ B5 := by
        intro hB
        have hle := abs_coord_le_norm (toPi5.symm y) 0
        rw [B5, Metric.mem_ball, dist_zero_right] at hB
        have hlt1 : |y 0| < 1 := lt_of_le_of_lt (by simpa [toPi5] using hle) hB
        linarith [(hyQ 0 trivial).1, (abs_lt.mp hlt1).2]
      unfold extBox5CFun at h2; dsimp only [Function.comp_apply] at h2
      rw [Set.indicator_of_notMem hnotB] at h2
      exact h1.symm.trans h2
    rw [ae_restrict_iff' box5_measurable] at hae_out
    have hex_y : ∃ y ∈ Qout, c₀ * (((32 : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by
      by_contra hall; push Not at hall
      have hsub : Qout ⊆ {y | ¬(y ∈ box5 → y ∈ Qout → c₀ * (((32 : ℝ)⁻¹ : ℝ) : ℂ) = 0)} :=
        fun y hy h => hall y hy (h (hQ_sub hy) hy)
      have h0 : volume Qout = 0 := measure_mono_null hsub (ae_iff.mp hae_out)
      exact hQ_pos.ne' h0
    obtain ⟨_, _, hmul0⟩ := hex_y
    exact (mul_eq_zero.mp hmul0).resolve_right (by norm_num)
  rw [hc0_zero, zero_smul] at heq_c0
  exact norm_eq_zero.mp (by rw [← extBox5C_norm_eq, heq_c0, norm_zero])

/-! ### Real Spectral Theorem for Compact Self-Adjoint Strictly Positive Operators -/

/-- On any closed nontrivial `R`-invariant subspace `M` of a real Hilbert space `E`,
a compact self-adjoint strictly positive operator `R` achieves its numerical radius `μ > 0`
at a unit eigenvector `e ∈ M`. -/
lemma exists_max_eigenvector_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {R : E →L[ℝ] E}
    (hsa : ∀ u v : E, @inner ℝ E _ (R u) v = @inner ℝ E _ u (R v))
    (hpos : ∀ u : E, u ≠ 0 → 0 < @inner ℝ E _ (R u) u)
    (hnorm : ∀ u : E, ‖R u‖ ≤ ‖u‖)
    (hcomp : TotallyBounded (R '' Metric.closedBall 0 1))
    {M : Submodule ℝ E} (hM_closed : IsClosed (M : Set E)) (hM_inv : ∀ u ∈ M, R u ∈ M)
    (hM_ne : ∃ u ∈ M, u ≠ 0) :
    ∃ (e : E) (μ : ℝ), e ∈ M ∧ ‖e‖ = 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ R e = μ • e ∧
      ∀ u ∈ M, @inner ℝ E _ (R u) u ≤ μ * ‖u‖ ^ 2 := by
  have hnonneg : ∀ u : E, 0 ≤ @inner ℝ E _ (R u) u := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp
    · exact (hpos u h0).le
  let S : Set ℝ := { r : ℝ | ∃ u ∈ M, ‖u‖ = 1 ∧ r = @inner ℝ E _ (R u) u }
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀, hu₀M, hu₀ne⟩ := hM_ne
    let e₀ : E := ‖u₀‖⁻¹ • u₀
    refine ⟨@inner ℝ E _ (R e₀) e₀, e₀, M.smul_mem _ hu₀M, ?_, rfl⟩
    dsimp [e₀]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀ne)]
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨u, _, hu1, rfl⟩
    calc @inner ℝ E _ (R u) u ≤ ‖R u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm u) (norm_nonneg u)
      _ = 1 := by rw [hu1]; norm_num
  let μ : ℝ := sSup S
  have hμ_pos : 0 < μ := by
    obtain ⟨u₀, hu₀M, hu₀ne⟩ := hM_ne
    let e₀ : E := ‖u₀‖⁻¹ • u₀
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp [e₀]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u₀),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀ne)]
    have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
    exact lt_of_lt_of_le (hpos e₀ he₀_ne) (le_csSup hS_bdd ⟨e₀, M.smul_mem _ hu₀M, he₀_norm, rfl⟩)
  have hμ_le1 : μ ≤ 1 := csSup_le hS_ne fun r hr => by
    rcases hr with ⟨u, _, hu1, rfl⟩
    calc @inner ℝ E _ (R u) u ≤ ‖R u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm u) (norm_nonneg u)
      _ = 1 := by rw [hu1]; norm_num
  have hRayleigh : ∀ u ∈ M, @inner ℝ E _ (R u) u ≤ μ * ‖u‖ ^ 2 := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; simp
    · let e₀ : E := ‖u‖⁻¹ • u
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp [e₀]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      have h1 : @inner ℝ E _ (R e₀) e₀ ≤ μ := le_csSup hS_bdd ⟨e₀, M.smul_mem _ hu, he₀_norm, rfl⟩
      have h2 : @inner ℝ E _ (R e₀) e₀ = @inner ℝ E _ (R u) u / ‖u‖ ^ 2 := by
        dsimp [e₀]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [norm_ne_zero_iff.mpr h0]
      rw [h2, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h0))] at h1
      exact h1
  have hR_le_μ : ∀ u ∈ M, ‖R u‖ ≤ μ * ‖u‖ := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · let v := R u
      by_cases hv0 : v = 0
      · dsimp [v] at hv0; rw [hv0, norm_zero]; positivity
      · let t : ℝ := ‖v‖ / ‖u‖
        have ht : 0 < t := div_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hu0)
        have hvM : v ∈ M := hM_inv u hu
        have hplus := hRayleigh (t • u + v) (M.add_mem (M.smul_mem _ hu) hvM)
        have hminus := hnonneg (t • u - v)
        have hpol : @inner ℝ E _ (R (t • u + v)) (t • u + v) -
            @inner ℝ E _ (R (t • u - v)) (t • u - v) = 4 * t * ‖v‖ ^ 2 := by
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, real_inner_smul_left, real_inner_smul_right]
          have h2 : @inner ℝ E _ (R v) u = ‖v‖ ^ 2 := (hsa v u).trans (real_inner_self_eq_norm_sq v)
          have h3 : @inner ℝ E _ (R u) v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
          rw [h2, h3]; ring
        have hnorm_sum : ‖t • u + v‖ ≤ 2 * ‖v‖ := by
          calc ‖t • u + v‖ ≤ ‖t • u‖ + ‖v‖ := norm_add_le _ _
            _ = t * ‖u‖ + ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
            _ = 2 * ‖v‖ := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hu0]; ring
        have hnorm_sq : ‖t • u + v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
          have := sq_le_sq' (by linarith [norm_nonneg (t • u + v)]) hnorm_sum; nlinarith
        have htle : t ≤ μ := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv0)]
        dsimp [t] at htle
        exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mp htle
  have hex_seq : ∀ n : ℕ, ∃ u ∈ M, ‖u‖ = 1 ∧ μ - 1 / ((n : ℝ) + 1) < @inner ℝ E _ (R u) u := fun n => by
    have hlt : μ - 1 / ((n : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨u, huM, hu1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨u, huM, hu1, hr⟩
  choose useq huM hu1 hu_lim_low using hex_seq
  have hdiff_zero : Tendsto (fun n => R (useq n) - μ • useq n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖R (useq n) - μ • useq n‖ ≤ Real.sqrt (2 * μ / ((n : ℝ) + 1)) := by
      intro n
      have hsq : ‖R (useq n) - μ • useq n‖ ^ 2 ≤ 2 * μ / ((n : ℝ) + 1) := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ_pos.le, hu1 n, mul_one]
        have hRu : ‖R (useq n)‖ ^ 2 ≤ μ ^ 2 := by
          have := hR_le_μ (useq n) (huM n); rw [hu1 n, mul_one] at this
          exact sq_le_sq' (by linarith [norm_nonneg (R (useq n))]) this
        have hlow := hu_lim_low n
        have : 2 * μ * (μ - 1 / ((n : ℝ) + 1)) ≤ 2 * μ * @inner ℝ E _ (R (useq n)) (useq n) := by nlinarith
        have hmul : 2 * μ * (1 / ((n : ℝ) + 1)) = 2 * μ / ((n : ℝ) + 1) := by ring
        linarith
      calc ‖R (useq n) - μ • useq n‖ = Real.sqrt (‖R (useq n) - μ • useq n‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * μ / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n : ℕ => 2 * μ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * μ)
    simpa using (h0.congr fun n => by ring : Tendsto (fun n : ℕ => 2 * μ / ((n : ℝ) + 1)) atTop (𝓝 0)).sqrt
  have hK_comp : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hcomp.closure, isClosed_closure.isComplete⟩
  have hmem_K : ∀ n : ℕ, R (useq n) ∈ closure (R '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨useq n, by rw [Metric.mem_closedBall, dist_zero_right, hu1 n], rfl⟩
  obtain ⟨y, _, φsub, hφ_mono, hR_lim⟩ := hK_comp.tendsto_subseq hmem_K
  let e : E := μ⁻¹ • y
  have hu_lim : Tendsto (fun n => useq (φsub n)) atTop (𝓝 e) := by
    have h1 : Tendsto (fun n => R (useq (φsub n)) - (R (useq (φsub n)) - μ • useq (φsub n)))
        atTop (𝓝 (y - 0)) := hR_lim.sub (hdiff_zero.comp hφ_mono.tendsto_atTop)
    rw [sub_zero] at h1
    refine (h1.const_smul μ⁻¹).congr fun n => ?_
    have hsub : R (useq (φsub n)) - (R (useq (φsub n)) - μ • useq (φsub n)) = μ • useq (φsub n) := by abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
  have heM : e ∈ M := hM_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun n => huM (φsub n))
  have he1 : ‖e‖ = 1 := by
    have h := hu_lim.norm
    have hconst : (fun n => ‖useq (φsub n)‖) = fun _ => (1 : ℝ) := funext fun n => hu1 (φsub n)
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hRe : R e = μ • e := by
    have h1 : Tendsto (fun n => R (useq (φsub n))) atTop (𝓝 (R e)) := (R.continuous.tendsto e).comp hu_lim
    rw [tendsto_nhds_unique h1 hR_lim]
    change y = μ • (μ⁻¹ • y)
    rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
  exact ⟨e, μ, heM, he1, hμ_pos, hμ_le1, hRe, hRayleigh⟩

private structure EigenPrefixR (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →L[ℝ] E) (M : Submodule ℝ E) (k : ℕ) where
  vec : Fin k → E
  val : Fin k → ℝ
  mem : ∀ i : Fin k, vec i ∈ M
  orthonorm : Orthonormal ℝ vec
  val_pos : ∀ i : Fin k, 0 < val i
  val_le1 : ∀ i : Fin k, val i ≤ 1
  eigen : ∀ i : Fin k, R (vec i) = val i • vec i
  isMax : ∀ i : Fin k, ∀ u ∈ M,
    (∀ j : Fin k, j < i → @inner ℝ E _ (vec j) u = 0) →
    @inner ℝ E _ (R u) u ≤ val i * ‖u‖ ^ 2

private lemma exists_mem_sub_orthogonal_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Submodule ℝ E} {k : ℕ} (v : Fin k → E)
    (hinf : ∃ f : Fin (k + 1) → E, (∀ m, f m ∈ M) ∧ LinearIndependent ℝ f) :
    ∃ u ∈ M ⊓ (Submodule.span ℝ (Set.range v))ᗮ, u ≠ 0 := by
  obtain ⟨f, hfM, hf⟩ := hinf
  let T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun c i => @inner ℝ E _ (v i) (∑ m : Fin (k + 1), c m • f m)
      map_add' := fun c₁ c₂ => by
        ext i; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun a c => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum, real_inner_smul_right] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp at hle
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨∑ m : Fin (k + 1), c m • f m, ⟨M.sum_mem fun m _ => M.smul_mem _ (hfM m), ?_⟩, ?_⟩
  · change _ ∈ (Submodule.span ℝ (Set.range v))ᗮ
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; exact congrFun (LinearMap.mem_ker.mp hc_ker) i
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul a y _ ih => rw [real_inner_smul_left, ih, mul_zero]
  · intro h0
    exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hf) c h0))

/-- Spectral theorem for a compact self-adjoint strictly positive operator on an infinite-dimensional
closed invariant subspace `M` of a real Hilbert space `E`. -/
lemma spectral_theorem_subspace_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : E →L[ℝ] E) {M : Submodule ℝ E}
    (hsa : ∀ u v : E, @inner ℝ E _ (R u) v = @inner ℝ E _ u (R v))
    (hpos : ∀ u : E, u ≠ 0 → 0 < @inner ℝ E _ (R u) u)
    (hnorm : ∀ u : E, ‖R u‖ ≤ ‖u‖)
    (hcomp : TotallyBounded (R '' Metric.closedBall 0 1))
    (hM_closed : IsClosed (M : Set E)) (hM_inv : ∀ u ∈ M, R u ∈ M)
    (hinf : ∀ k : ℕ, ∃ f : Fin (k + 1) → E, (∀ m, f m ∈ M) ∧ LinearIndependent ℝ f) :
    ∃ (φ : ℕ → E) (μ : ℕ → ℝ),
      (∀ k : ℕ, φ k ∈ M) ∧
      Orthonormal ℝ φ ∧
      (∀ k : ℕ, 0 < μ k ∧ μ k ≤ 1) ∧
      Antitone μ ∧
      Tendsto μ atTop (𝓝 0) ∧
      (∀ k : ℕ, R (φ k) = μ k • φ k) ∧
      (∀ w ∈ M, (∀ k : ℕ, @inner ℝ E _ (φ k) w = 0) → w = 0) := by
  let step : ∀ k : ℕ, EigenPrefixR E R M k → EigenPrefixR E R M (k + 1) := fun k prev =>
    let Nsub : Submodule ℝ E := M ⊓ (Submodule.span ℝ (Set.range prev.vec))ᗮ
    have hN_closed : IsClosed (Nsub : Set E) := hM_closed.inter (Submodule.isClosed_orthogonal _)
    have hN_inv : ∀ u ∈ Nsub, R u ∈ Nsub := fun u hu => ⟨hM_inv u hu.1, by
      change R u ∈ (Submodule.span ℝ (Set.range prev.vec))ᗮ
      rw [Submodule.mem_orthogonal]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        rw [← hsa, prev.eigen i, real_inner_smul_left,
          (Submodule.mem_orthogonal _ _).mp hu.2 _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul a y _ ih => rw [real_inner_smul_left, ih, mul_zero]⟩
    have hN_ne : ∃ u ∈ Nsub, u ≠ 0 := exists_mem_sub_orthogonal_ne_zero prev.vec (hinf k)
    have hex := exists_max_eigenvector_real hsa hpos hnorm hcomp hN_closed hN_inv hN_ne
    let e := hex.choose
    let μ := hex.choose_spec.choose
    have hsp : e ∈ Nsub ∧ ‖e‖ = 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ R e = μ • e ∧
        ∀ u ∈ Nsub, @inner ℝ E _ (R u) u ≤ μ * ‖u‖ ^ 2 := hex.choose_spec.choose_spec
    { vec := Fin.snoc prev.vec e
      val := Fin.snoc prev.val μ
      mem := fun i => Fin.lastCases (by rw [Fin.snoc_last]; exact hsp.1.1)
        (fun i' => by rw [Fin.snoc_castSucc]; exact prev.mem i') i
      orthonorm := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last, hsp.2.1]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne']
            exact (Submodule.mem_orthogonal' _ _).mp hsp.1.2 (prev.vec j') (Submodule.subset_span ⟨j', rfl⟩)
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i').ne]
            exact (Submodule.mem_orthogonal _ _).mp hsp.1.2 (prev.vec i') (Submodule.subset_span ⟨i', rfl⟩)
          · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
            exact orthonormal_iff_ite.mp prev.orthonorm i' j'
      val_pos := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.val_pos i']) i
      val_le1 := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.val_le1 i']) i
      eigen := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.eigen i']) i
      isMax := fun i => Fin.lastCases
        (fun u huM hu => by
          simp only [Fin.snoc_last]
          apply hsp.2.2.2.2.2 u ⟨huM, ?_⟩
          change u ∈ (Submodule.span ℝ (Set.range prev.vec))ᗮ
          rw [Submodule.mem_orthogonal]
          intro x hx
          induction hx using Submodule.span_induction with
          | mem y hy => rcases hy with ⟨j, rfl⟩; simpa [Fin.snoc_castSucc] using hu j.castSucc (Fin.castSucc_lt_last j)
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
          | smul a y _ ih => rw [real_inner_smul_left, ih, mul_zero])
        (fun i' u huM hu => by
          simp only [Fin.snoc_castSucc]
          exact prev.isMax i' u huM fun j hj => by
            simpa [Fin.snoc_castSucc] using hu j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj))
        i }
  let pref0 : EigenPrefixR E R M 0 :=
    { vec := Fin.elim0, val := Fin.elim0, mem := fun i => Fin.elim0 i,
      orthonorm := by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
      val_pos := fun i => Fin.elim0 i, val_le1 := fun i => Fin.elim0 i,
      eigen := fun i => Fin.elim0 i, isMax := fun i => Fin.elim0 i }
  let pref : ∀ k : ℕ, EigenPrefixR E R M k := Nat.rec pref0 step
  let φ : ℕ → E := fun n => (pref (n + 1)).vec (Fin.last n)
  let μ : ℕ → ℝ := fun n => (pref (n + 1)).val (Fin.last n)
  have hcoh : ∀ (k : ℕ) (i : Fin k), (pref k).vec i = φ i.1 ∧ (pref k).val i = μ i.1 := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      refine Fin.lastCases ⟨rfl, rfl⟩ (fun i' => by simp only [pref, step, Fin.snoc_castSucc]; exact ih i') i
  have hφ_mem : ∀ k : ℕ, φ k ∈ M := fun k => (pref (k + 1)).mem (Fin.last k)
  have hφ_ortho : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro m n
    let N := max m n + 1
    have hm : m < N := by dsimp [N]; omega
    have hn : n < N := by dsimp [N]; omega
    rw [← (hcoh N ⟨m, hm⟩).1, ← (hcoh N ⟨n, hn⟩).1]
    simpa [Fin.ext_iff] using orthonormal_iff_ite.mp (pref N).orthonorm ⟨m, hm⟩ ⟨n, hn⟩
  have hμ_bounds : ∀ k : ℕ, 0 < μ k ∧ μ k ≤ 1 := fun k =>
    ⟨(pref (k + 1)).val_pos (Fin.last k), (pref (k + 1)).val_le1 (Fin.last k)⟩
  have hφ_eigen : ∀ k : ℕ, R (φ k) = μ k • φ k := fun k => (pref (k + 1)).eigen (Fin.last k)
  have hμ_anti : Antitone μ := antitone_nat_of_succ_le fun k => by
    have h1 := (pref (k + 2)).isMax ⟨k, by omega⟩ (φ (k + 1)) (hφ_mem (k + 1)) fun j hj => by
      rw [(hcoh (k + 2) j).1]
      have hne : j.1 ≠ k + 1 := by have : j.1 < k := hj; omega
      simpa [hne] using orthonormal_iff_ite.mp hφ_ortho j.1 (k + 1)
    rw [(hcoh (k + 2) ⟨k, by omega⟩).2, hφ_eigen (k + 1), real_inner_smul_left,
      real_inner_self_eq_norm_sq, hφ_ortho.1 (k + 1)] at h1
    simpa using h1
  have hμ_zero : Tendsto μ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot; push Not at hnot
    have hge : ∀ k : ℕ, ε ≤ μ k := fun k => by
      obtain ⟨m, hm, hdist⟩ := hnot k
      rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_bounds m).1] at hdist
      exact hdist.trans (hμ_anti hm)
    have hK_comp : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hcomp.closure, isClosed_closure.isComplete⟩
    have hmem_K : ∀ k : ℕ, R (φ k) ∈ closure (R '' Metric.closedBall 0 1) := fun k =>
      subset_closure ⟨φ k, by rw [Metric.mem_closedBall, dist_zero_right, hφ_ortho.1 k], rfl⟩
    obtain ⟨y, _, sub, hsub_mono, hlim⟩ := hK_comp.tendsto_subseq hmem_K
    have hcauchy := Metric.cauchySeq_iff.mp hlim.cauchySeq
    obtain ⟨N₀, hN₀⟩ := hcauchy ε hε
    have hdist_lt := hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
    dsimp only [Function.comp_apply] at hdist_lt
    rw [dist_eq_norm, hφ_eigen (sub N₀), hφ_eigen (sub (N₀ + 1))] at hdist_lt
    have hne : sub N₀ ≠ sub (N₀ + 1) := (hsub_mono (Nat.lt_succ_self N₀)).ne
    have hsq : ‖μ (sub N₀) • φ (sub N₀) - μ (sub (N₀ + 1)) • φ (sub (N₀ + 1))‖ ^ 2 =
        μ (sub N₀) ^ 2 + μ (sub (N₀ + 1)) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp hφ_ortho (sub N₀) (sub (N₀ + 1)), if_neg hne,
        mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_of_nonneg (hμ_bounds (sub N₀)).1.le,
        Real.norm_of_nonneg (hμ_bounds (sub (N₀ + 1))).1.le,
        hφ_ortho.1 (sub N₀), hφ_ortho.1 (sub (N₀ + 1)), mul_one, mul_one]
    have hge_sq : ε ^ 2 ≤ μ (sub N₀) ^ 2 + μ (sub (N₀ + 1)) ^ 2 := by
      have h1 : ε ^ 2 ≤ μ (sub N₀) ^ 2 := sq_le_sq' (by linarith [(hμ_bounds (sub N₀)).1]) (hge (sub N₀))
      linarith [sq_nonneg (μ (sub (N₀ + 1)))]
    have hlt_sq : ‖μ (sub N₀) • φ (sub N₀) - μ (sub (N₀ + 1)) • φ (sub (N₀ + 1))‖ ^ 2 < ε ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (μ (sub N₀) • φ (sub N₀) - μ (sub (N₀ + 1)) • φ (sub (N₀ + 1)))]) hdist_lt
    linarith
  have hcomp_M : ∀ w ∈ M, (∀ k : ℕ, @inner ℝ E _ (φ k) w = 0) → w = 0 := by
    intro w hwM hw0
    by_contra hw_ne
    have hle : ∀ k : ℕ, @inner ℝ E _ (R w) w ≤ μ k * ‖w‖ ^ 2 := fun k =>
      (pref (k + 1)).isMax (Fin.last k) w hwM fun j _ => by rw [(hcoh (k + 1) j).1]; exact hw0 j.1
    have hlim_0 : Tendsto (fun k => μ k * ‖w‖ ^ 2) atTop (𝓝 0) := by simpa using hμ_zero.mul_const (‖w‖ ^ 2)
    have hle0 : @inner ℝ E _ (R w) w ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_0 hle
    linarith [hpos w hw_ne]
  exact ⟨φ, μ, hφ_mem, hφ_ortho, hμ_bounds, hμ_anti, hμ_zero, hφ_eigen, hcomp_M⟩

/-! ## Part 3: 5D Radial Integration, Explicit Radial Eigenfunctions & Simplicity of `λ₀` -/

/-- Surface area constant `ω₄ = 5 · vol(B5) > 0` for radial integration on `ℝ⁵`. -/
noncomputable def ω4 : ℝ := (5 : ℝ) * (volume : Measure (EN 5)).real B5

lemma ω4_pos : 0 < ω4 := by
  unfold ω4
  have hvol_pos : 0 < volume B5 := Metric.measure_ball_pos volume (0 : EN 5) zero_lt_one
  have hreal_pos : 0 < (volume : Measure (EN 5)).real B5 :=
    ENNReal.toReal_pos hvol_pos.ne' B5_vol_lt_top.ne
  positivity

/-- 5D radial integration formula on `B5 = B(0, 1) ⊂ ℝ⁵`. -/
lemma integral_B5_radial (f : ℝ → ℝ) :
    ∫ x in B5, f ‖x‖ = ω4 * ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * f r := by
  rw [← integral_indicator B5_measurable]
  have hind : B5.indicator (fun x : EN 5 => f ‖x‖) = fun x : EN 5 => (Set.Iio (1 : ℝ)).indicator f ‖x‖ := by
    ext x
    by_cases hx : x ∈ B5
    · have hlt : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Iio.mpr hlt)]
    · have hge : ¬ ‖x‖ < 1 := fun h => hx (by simpa [B5, Metric.mem_ball, dist_zero_right] using h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Iio (1 : ℝ) from hge)]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EN 5)) ((Set.Iio (1 : ℝ)).indicator f)]
  have hdim : Module.finrank ℝ (EN 5) = 5 := finrank_euclideanSpace_fin
  rw [hdim]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [show (5 : ℕ) - 1 = 4 from rfl, ← mul_assoc]
  change ω4 * (∫ y in Set.Ioi (0 : ℝ), y ^ 4 * (Set.Iio (1 : ℝ)).indicator f y) = _
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), y ^ 4 * (Set.Iio (1 : ℝ)).indicator f y =
      ∫ y in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun r => r ^ 4 * f r) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    by_cases h1 : y < 1
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr h1), Set.indicator_of_mem (show y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hy, h1⟩)]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Iio (1 : ℝ) from h1), mul_zero,
        Set.indicator_of_notMem (fun h => h1 h.2)]
  rw [hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) from fun _ h => h.1)]

/-- 5D radial integration on a sub-ball `B(0, R) ⊆ B5`. -/
lemma integral_ball_radial {R : ℝ} (_hR0 : 0 < R) (hR1 : R ≤ 1) (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : EN 5) R, f ‖x‖ = ω4 * ∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r := by
  have h := integral_B5_radial ((Set.Iio R).indicator f)
  have hL : ∫ x in B5, (Set.Iio R).indicator f ‖x‖ = ∫ x in Metric.ball (0 : EN 5) R, f ‖x‖ := by
    rw [← integral_indicator B5_measurable, ← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; ext x
    by_cases hx : ‖x‖ < R
    · have hB : x ∈ B5 := by simp [B5, Metric.mem_ball, dist_zero_right]; linarith
      have hR : x ∈ Metric.ball (0 : EN 5) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [Set.indicator_of_mem hB, Set.indicator_of_mem hR, Set.indicator_of_mem (Set.mem_Iio.mpr hx)]
    · have hnotR : x ∉ Metric.ball (0 : EN 5) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_notMem hnotR]
      by_cases hB : x ∈ B5
      · rw [Set.indicator_of_mem hB, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Iio R from hx)]
      · rw [Set.indicator_of_notMem hB]
  have hR' : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (Set.Iio R).indicator f r =
      ∫ r in Set.Ioo (0 : ℝ) R, r ^ 4 * f r := by
    have hc : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (Set.Iio R).indicator f r =
        ∫ r in Set.Ioo (0 : ℝ) 1, (Set.Ioo (0 : ℝ) R).indicator (fun t => t ^ 4 * f t) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      by_cases hlt : r < R
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) R from ⟨hr.1, hlt⟩)]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Iio R from hlt), mul_zero,
          Set.indicator_of_notMem (fun h => hlt h.2)]
    rw [hc, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (show Set.Ioo (0 : ℝ) R ⊆ Set.Ioo (0 : ℝ) 1 from fun r hr => ⟨hr.1, lt_of_lt_of_le hr.2 hR1⟩)]
  rw [← hL, h, hR']

/-- 5D radial integration on an annulus `{a < ‖x‖ < b} ⊆ B5`. -/
lemma integral_annulus_radial {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (f : ℝ → ℝ) :
    ∫ x in {x : EN 5 | a < ‖x‖ ∧ ‖x‖ < b}, f ‖x‖ = ω4 * ∫ r in Set.Ioo a b, r ^ 4 * f r := by
  have h := integral_B5_radial ((Set.Ioo a b).indicator f)
  have hmeas : MeasurableSet {x : EN 5 | a < ‖x‖ ∧ ‖x‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hL : ∫ x in B5, (Set.Ioo a b).indicator f ‖x‖ =
      ∫ x in {x : EN 5 | a < ‖x‖ ∧ ‖x‖ < b}, f ‖x‖ := by
    rw [← integral_indicator B5_measurable, ← integral_indicator hmeas]
    congr 1; ext x
    by_cases hx : a < ‖x‖ ∧ ‖x‖ < b
    · have hB : x ∈ B5 := by simp [B5, Metric.mem_ball, dist_zero_right]; linarith [hx.2]
      simp [Set.indicator_of_mem hB, Set.indicator_of_mem (show x ∈ {x : EN 5 | a < ‖x‖ ∧ ‖x‖ < b} from hx),
        Set.indicator_of_mem (show ‖x‖ ∈ Set.Ioo a b from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x : EN 5 | a < ‖x‖ ∧ ‖x‖ < b} from hx)]
      by_cases hB : x ∈ B5
      · rw [Set.indicator_of_mem hB, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Ioo a b from hx)]
      · rw [Set.indicator_of_notMem hB]
  have hR' : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (Set.Ioo a b).indicator f r =
      ∫ r in Set.Ioo a b, r ^ 4 * f r := by
    have hc : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (Set.Ioo a b).indicator f r =
        ∫ r in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (fun t => t ^ 4 * f t) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      by_cases hlt : r ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hlt]
      · rw [Set.indicator_of_notMem hlt, mul_zero, Set.indicator_of_notMem hlt]
    rw [hc, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (show Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 from fun r hr => ⟨lt_of_le_of_lt ha hr.1, lt_of_lt_of_le hr.2 hb⟩)]
  rw [← hL, h, hR']

private lemma integrableOn_mul_bdd {O : Set (EN 5)} {f g : EN 5 → ℝ} {C : ℝ}
    (hf : IntegrableOn f O volume) (hg : AEStronglyMeasurable g (volume.restrict O))
    (hbd : ∀ᵐ x ∂(volume.restrict O), ‖g x‖ ≤ C) :
    IntegrableOn (fun x => f x * g x) O volume :=
  (hf.bdd_mul hg hbd).congr (ae_of_all _ fun _ => mul_comm _ _)

private lemma memLp_bdd_mul {μ : Measure (EN 5)} {c f : EN 5 → ℝ} {C : ℝ}
    (hf : MemLp f 2 μ) (hc : AEStronglyMeasurable c μ) (hbd : ∀ᵐ x ∂μ, |c x| ≤ C) :
    MemLp (fun x => c x * f x) 2 μ :=
  (hf.norm.const_mul (max C 0)).mono' (hc.mul hf.aestronglyMeasurable)
    (hbd.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left C 0)) (abs_nonneg _))

private lemma integrableOn_sq_of_continuous_compactSupport {f : EN 5 → ℝ}
    (hfc : Continuous f) (hfcs : HasCompactSupport f) :
    IntegrableOn (fun x => (f x) ^ 2) B5 volume :=
  (((continuous_pow 2).comp hfc).integrable_of_hasCompactSupport
    (hfcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))).integrableOn

/-! ### Smooth Step Function `step01`, Radial Cutoffs & Norm Derivatives Away from `0` -/

private noncomputable def bump12 : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Smooth non-increasing cutoff `step01 : ℝ → ℝ`: `= 1` on `(-∞, 0]`, `= 0` on `[1, ∞)`, in `[0, 1]`. -/
private noncomputable def step01 (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else bump12 (t + 1)

private lemma step01_eq_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : step01 t = 1 := by
  unfold step01; rw [if_pos ht]

private lemma step01_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : step01 t = 0 := by
  unfold step01
  rw [if_neg (by linarith)]
  refine bump12.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  change (2 : ℝ) ≤ t + 1
  linarith

private lemma step01_nonneg (t : ℝ) : 0 ≤ step01 t := by
  unfold step01; split_ifs
  · exact zero_le_one
  · exact bump12.nonneg

private lemma step01_le_one (t : ℝ) : step01 t ≤ 1 := by
  unfold step01; split_ifs
  · exact le_rfl
  · exact bump12.le_one

private lemma step01_eq_bump12_of_gt {t : ℝ} (ht : -1 < t) : step01 t = bump12 (t + 1) := by
  unfold step01
  split_ifs with h0
  · refine (bump12.one_of_mem_closedBall ?_).symm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    change t + 1 ≤ (1 : ℝ); linarith
  · rfl

private lemma step01_contDiff : ContDiff ℝ (⊤ : ℕ∞) step01 := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 0
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr ht)) fun s hs =>
        step01_eq_one_of_nonpos (Set.mem_Iio.mp hs).le)
  · have hgt : (-1 : ℝ) < t := by linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => bump12 (s + 1)) t :=
      (bump12.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
    exact hcd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)) fun s hs =>
        step01_eq_bump12_of_gt (Set.mem_Ioi.mp hs))

private lemma deriv_step01_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Ioo (0 : ℝ) 1) :
    deriv step01 t = 0 := by
  by_cases h0 : t < 0
  · have hev : step01 =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr h0)) fun s hs =>
        step01_eq_one_of_nonpos (Set.mem_Iio.mp hs).le
    rw [hev.deriv_eq, deriv_const]
  · by_cases h1 : 1 < t
    · have hev : step01 =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h1)) fun s hs =>
          step01_eq_zero_of_one_le (Set.mem_Ioi.mp hs).le
      rw [hev.deriv_eq, deriv_const]
    · have hcont : Continuous (deriv step01) :=
        (contDiff_one_iff_deriv.mp (step01_contDiff.of_le (by simp))).2
      have hor : t = 0 ∨ t = 1 := by
        simp only [Set.mem_Ioo, not_and, not_lt] at ht
        by_cases h0' : t = 0
        · exact Or.inl h0'
        · have hpos : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0')
          exact Or.inr (le_antisymm (not_lt.mp h1) (ht hpos))
      rcases hor with rfl | rfl
      · have hlim : Tendsto (fun n : ℕ => deriv step01 (- (1 / ((n : ℝ) + 1)))) atTop (𝓝 (deriv step01 0)) := by
          have harg : Tendsto (fun n : ℕ => - (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          exact hcont.continuousAt.tendsto.comp harg
        have hzero : (fun n : ℕ => deriv step01 (- (1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
          ext n
          have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
          have hev : step01 =ᶠ[𝓝 (-(1 / ((n : ℝ) + 1)))] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hneg)) fun s hs =>
              step01_eq_one_of_nonpos (Set.mem_Iio.mp hs).le
          rw [hev.deriv_eq, deriv_const]
        rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · have hlim : Tendsto (fun n : ℕ => deriv step01 (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv step01 1)) := by
          have harg : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
          exact hcont.continuousAt.tendsto.comp harg
        have hzero : (fun n : ℕ => deriv step01 (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
          ext n
          have hgt1 : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : step01 =ᶠ[𝓝 (1 + 1 / ((n : ℝ) + 1))] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt1)) fun s hs =>
              step01_eq_zero_of_one_le (Set.mem_Ioi.mp hs).le
          rw [hev.deriv_eq, deriv_const]
        rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma exists_bound_deriv_step01 : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ t : ℝ, |deriv step01 t| ≤ M₀ := by
  have hcont : Continuous (deriv step01) :=
    (contDiff_one_iff_deriv.mp (step01_contDiff.of_le (by simp))).2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
  · rw [deriv_step01_eq_zero_of_not_mem ht, abs_zero]; positivity

private noncomputable def Mstep : ℝ := exists_bound_deriv_step01.choose

private lemma Mstep_pos : 0 < Mstep := exists_bound_deriv_step01.choose_spec.1

private lemma abs_deriv_step01_le (t : ℝ) : |deriv step01 t| ≤ Mstep :=
  exists_bound_deriv_step01.choose_spec.2 t

/-- Smoothness and directional derivative of `x ↦ ‖x‖` on `EN 5 \ {0}`. -/
private lemma contDiffAt_norm_EN5 {x : EN 5} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => ‖y‖) x := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : EN 5 => ‖y‖ ^ 2) := by
    have : (fun y : EN 5 => ‖y‖ ^ 2) = fun y => @inner ℝ (EN 5) _ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [this]; exact contDiff_id.inner ℝ contDiff_id
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => Real.sqrt (‖y‖ ^ 2)) x :=
    hsq.contDiffAt.sqrt (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hx)))
  exact hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)

private lemma hasDerivAt_norm_line {x : EN 5} (hx : x ≠ 0) (j : Fin 5) :
    HasDerivAt (fun s : ℝ => ‖x + s • EuclideanSpace.single j (1 : ℝ)‖) (x j / ‖x‖) 0 := by
  have hsq_eq : (fun s : ℝ => ‖x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) =
      fun s => ‖x‖ ^ 2 + 2 * x j * s + s ^ 2 := by
    ext s
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial,
      norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one, sq_abs]
    ring
  have hd_sq : HasDerivAt (fun s : ℝ => ‖x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) (2 * x j) 0 := by
    rw [hsq_eq]
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * x j)).const_add (‖x‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)
    exact h1.congr_deriv (by simp)
  have hpos : ‖x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 ≠ 0 := by
    simpa using ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hsqrt := hd_sq.sqrt hpos
  have heq : (fun s : ℝ => Real.sqrt (‖x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2)) =
      fun s => ‖x + s • EuclideanSpace.single j (1 : ℝ)‖ :=
    funext fun s => Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hsqrt
  refine hsqrt.congr_deriv ?_
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg x)]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

private lemma pderiv_radial_eq {F : ℝ → ℝ} {F' : ℝ} {x : EN 5} (hx : x ≠ 0)
    (hF : HasDerivAt F F' ‖x‖) (hdiff : DifferentiableAt ℝ (fun y : EN 5 => F ‖y‖) x) (j : Fin 5) :
    pderiv j (fun y : EN 5 => F ‖y‖) x = F' * (x j / ‖x‖) := by
  have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hfd0 : HasFDerivAt (fun y : EN 5 => F ‖y‖) (fderiv ℝ (fun y : EN 5 => F ‖y‖) x)
      (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by simpa using hdiff.hasFDerivAt
  have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
  have h2 := (by simpa using hF : HasDerivAt F F' ‖x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖).comp
    (0 : ℝ) (hasDerivAt_norm_line hx j)
  exact h1.unique h2

/-- Smooth origin cutoff `originCut η x = 1 - step01 ((‖x‖ - η) / η)`:
`0` for `‖x‖ ≤ η`, `1` for `‖x‖ ≥ 2η`, gradient `≤ Mstep / η` supported in `η < ‖x‖ < 2η`. -/
private noncomputable def originCut (η : ℝ) (x : EN 5) : ℝ :=
  1 - step01 ((‖x‖ - η) / η)

private lemma originCut_eq_zero {η : ℝ} (hη : 0 < η) {x : EN 5} (hx : ‖x‖ ≤ η) :
    originCut η x = 0 := by
  unfold originCut
  rw [step01_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), sub_self]

private lemma originCut_eq_one {η : ℝ} (hη : 0 < η) {x : EN 5} (hx : 2 * η ≤ ‖x‖) :
    originCut η x = 1 := by
  unfold originCut
  have h1 : 1 ≤ (‖x‖ - η) / η := by rw [one_le_div hη]; linarith
  rw [step01_eq_zero_of_one_le h1, sub_zero]

private lemma originCut_nonneg (η : ℝ) (x : EN 5) : 0 ≤ originCut η x := by
  unfold originCut; linarith [step01_le_one ((‖x‖ - η) / η)]

private lemma originCut_le_one (η : ℝ) (x : EN 5) : originCut η x ≤ 1 := by
  unfold originCut; linarith [step01_nonneg ((‖x‖ - η) / η)]

private lemma originCut_contDiff {η : ℝ} (hη : 0 < η) : ContDiff ℝ (⊤ : ℕ∞) (originCut η) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun y hy =>
        originCut_eq_zero hη (show ‖y‖ < η by simpa [Metric.mem_ball, dist_zero_right] using hy).le)
  · have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => (‖y‖ - η) / η) x :=
      ((contDiffAt_norm_EN5 hx).sub contDiffAt_const).div_const η
    exact contDiffAt_const.sub (step01_contDiff.contDiffAt.comp x hlin)

private lemma pderiv_originCut_bound {η : ℝ} (hη : 0 < η) (j : Fin 5) (x : EN 5) :
    (‖x‖ ≤ η ∨ 2 * η ≤ ‖x‖ → pderiv j (originCut η) x = 0) ∧
    |pderiv j (originCut η) x| ≤ Mstep / η := by
  have hMs := Mstep_pos
  by_cases hx0 : x = 0
  · subst hx0
    have hev : originCut η =ᶠ[𝓝 (0 : EN 5)] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun y hy =>
        originCut_eq_zero hη (show ‖y‖ < η by simpa [Metric.mem_ball, dist_zero_right] using hy).le
    have h0 : pderiv j (originCut η) 0 = 0 := by
      unfold pderiv; rw [hev.fderiv_eq, fderiv_const_apply]; simp
    exact ⟨fun _ => h0, by rw [h0, abs_zero]; positivity⟩
  · let F : ℝ → ℝ := fun r => 1 - step01 ((r - η) / η)
    have hF_d : HasDerivAt F (-(deriv step01 ((‖x‖ - η) / η) * (1 / η))) ‖x‖ := by
      have ha : HasDerivAt (fun r : ℝ => (r - η) / η) (1 / η) ‖x‖ :=
        (((hasDerivAt_id ‖x‖).sub_const η).div_const η).congr_deriv (by ring)
      have hs : HasDerivAt step01 (deriv step01 ((‖x‖ - η) / η)) ((‖x‖ - η) / η) :=
        (step01_contDiff.differentiable (by simp) _).hasDerivAt
      exact ((hasDerivAt_const ‖x‖ (1 : ℝ)).sub (hs.comp ‖x‖ ha)).congr_deriv (zero_sub _)
    have hpd : pderiv j (originCut η) x =
        -(deriv step01 ((‖x‖ - η) / η) * (1 / η)) * (x j / ‖x‖) :=
      pderiv_radial_eq hx0 hF_d ((originCut_contDiff hη).differentiable (by simp) x) j
    constructor
    · rintro (hle | hge)
      · have hnot : (‖x‖ - η) / η ∉ Set.Ioo (0 : ℝ) 1 := fun h => by
          have : 0 < ‖x‖ - η := (div_pos_iff_of_pos_right hη).mp h.1
          linarith
        rw [hpd, deriv_step01_eq_zero_of_not_mem hnot]; ring
      · have hnot : (‖x‖ - η) / η ∉ Set.Ioo (0 : ℝ) 1 := fun h => by
          have : ‖x‖ - η < η := (div_lt_one hη).mp h.2
          linarith
        rw [hpd, deriv_step01_eq_zero_of_not_mem hnot]; ring
    · rw [hpd]
      simp only [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hη, abs_of_pos (norm_pos_iff.mpr hx0)]
      have hcoord : |x j| / ‖x‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hx0)).mpr (abs_coord_le_norm x j)
      calc |deriv step01 ((‖x‖ - η) / η)| * (1 / η) * (|x j| / ‖x‖)
          ≤ Mstep * (1 / η) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (abs_deriv_step01_le _) (by positivity))
              hcoord (by positivity) (by positivity)
        _ = Mstep / η := by ring

/-- Smooth boundary cutoff `bdryCut δ x = step01 ((‖x‖ - (1 - 2δ)) / δ)` (for `0 < δ < 1/4`):
`1` for `‖x‖ ≤ 1 - 2δ`, `0` for `‖x‖ ≥ 1 - δ`, gradient `≤ Mstep / δ` supported in `1 - 2δ < ‖x‖ < 1 - δ`. -/
private noncomputable def bdryCut (δ : ℝ) (x : EN 5) : ℝ :=
  step01 ((‖x‖ - (1 - 2 * δ)) / δ)

private lemma bdryCut_eq_one {δ : ℝ} (hδ : 0 < δ) {x : EN 5} (hx : ‖x‖ ≤ 1 - 2 * δ) :
    bdryCut δ x = 1 := by
  unfold bdryCut
  exact step01_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

private lemma bdryCut_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : EN 5} (hx : 1 - δ ≤ ‖x‖) :
    bdryCut δ x = 0 := by
  unfold bdryCut
  have h1 : 1 ≤ (‖x‖ - (1 - 2 * δ)) / δ := by rw [one_le_div hδ]; linarith
  exact step01_eq_zero_of_one_le h1

private lemma bdryCut_nonneg (δ : ℝ) (x : EN 5) : 0 ≤ bdryCut δ x := step01_nonneg _

private lemma bdryCut_le_one (δ : ℝ) (x : EN 5) : bdryCut δ x ≤ 1 := step01_le_one _

private lemma bdryCut_contDiff {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (bdryCut δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hrad : (0 : ℝ) < 1 - 2 * δ := by linarith
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrad)) fun y hy =>
        bdryCut_eq_one hδ (show ‖y‖ < 1 - 2 * δ by simpa [Metric.mem_ball, dist_zero_right] using hy).le)
  · have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => (‖y‖ - (1 - 2 * δ)) / δ) x :=
      ((contDiffAt_norm_EN5 hx).sub contDiffAt_const).div_const δ
    exact step01_contDiff.contDiffAt.comp x hlin

private lemma pderiv_bdryCut_bound {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (j : Fin 5) (x : EN 5) :
    (‖x‖ ≤ 1 - 2 * δ ∨ 1 - δ ≤ ‖x‖ → pderiv j (bdryCut δ) x = 0) ∧
    |pderiv j (bdryCut δ) x| ≤ Mstep / δ := by
  have hMs := Mstep_pos
  by_cases hx0 : x = 0
  · subst hx0
    have hrad : (0 : ℝ) < 1 - 2 * δ := by linarith
    have hev : bdryCut δ =ᶠ[𝓝 (0 : EN 5)] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrad)) fun y hy =>
        bdryCut_eq_one hδ (show ‖y‖ < 1 - 2 * δ by simpa [Metric.mem_ball, dist_zero_right] using hy).le
    have h0 : pderiv j (bdryCut δ) 0 = 0 := by
      unfold pderiv; rw [hev.fderiv_eq, fderiv_const_apply]; simp
    exact ⟨fun _ => h0, by rw [h0, abs_zero]; positivity⟩
  · let F : ℝ → ℝ := fun r => step01 ((r - (1 - 2 * δ)) / δ)
    have hF_d : HasDerivAt F (deriv step01 ((‖x‖ - (1 - 2 * δ)) / δ) * (1 / δ)) ‖x‖ := by
      have ha : HasDerivAt (fun r : ℝ => (r - (1 - 2 * δ)) / δ) (1 / δ) ‖x‖ :=
        (((hasDerivAt_id ‖x‖).sub_const (1 - 2 * δ)).div_const δ).congr_deriv (by ring)
      have hs : HasDerivAt step01 (deriv step01 ((‖x‖ - (1 - 2 * δ)) / δ)) ((‖x‖ - (1 - 2 * δ)) / δ) :=
        (step01_contDiff.differentiable (by simp) _).hasDerivAt
      exact hs.comp ‖x‖ ha
    have hpd : pderiv j (bdryCut δ) x =
        (deriv step01 ((‖x‖ - (1 - 2 * δ)) / δ) * (1 / δ)) * (x j / ‖x‖) :=
      pderiv_radial_eq hx0 hF_d ((bdryCut_contDiff hδ hδ4).differentiable (by simp) x) j
    constructor
    · rintro (hle | hge)
      · have hnot : (‖x‖ - (1 - 2 * δ)) / δ ∉ Set.Ioo (0 : ℝ) 1 := fun h => by
          have : 0 < ‖x‖ - (1 - 2 * δ) := (div_pos_iff_of_pos_right hδ).mp h.1
          linarith
        rw [hpd, deriv_step01_eq_zero_of_not_mem hnot]; ring
      · have hnot : (‖x‖ - (1 - 2 * δ)) / δ ∉ Set.Ioo (0 : ℝ) 1 := fun h => by
          have : ‖x‖ - (1 - 2 * δ) < δ := (div_lt_one hδ).mp h.2
          linarith
        rw [hpd, deriv_step01_eq_zero_of_not_mem hnot]; ring
    · rw [hpd]
      simp only [abs_mul, abs_div, abs_one, abs_of_pos hδ, abs_of_pos (norm_pos_iff.mpr hx0)]
      have hcoord : |x j| / ‖x‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hx0)).mpr (abs_coord_le_norm x j)
      calc |deriv step01 ((‖x‖ - (1 - 2 * δ)) / δ)| * (1 / δ) * (|x j| / ‖x‖)
          ≤ Mstep * (1 / δ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (abs_deriv_step01_le _) (by positivity))
              hcoord (by positivity) (by positivity)
        _ = Mstep / δ := by ring

/-! ### Positive Roots `muRoot k` of `tan μ = μ` in `((k + 1)π, (k + 1)π + π/2)` -/

private lemma exists_muRoot (k : ℕ) :
    ∃ μ ∈ Set.Ioo (((k + 1 : ℕ) : ℝ) * Real.pi) (((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2),
      Real.sin μ = μ * Real.cos μ := by
  let a : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  let b : ℝ := a + Real.pi / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let h : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hcont : ContinuousOn h (Set.Icc a b) := by fun_prop
  have hha : h a = - a * (-1 : ℝ) ^ (k + 1) := by
    dsimp [h, a]; rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hhb : h b = (-1 : ℝ) ^ (k + 1) := by
    dsimp [h, b, a]
    rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  rcases neg_one_pow_eq_or ℝ (k + 1) with hpow | hpow
  · rw [hpow, mul_one] at hha; rw [hpow] at hhb
    have h0 : (0 : ℝ) ∈ Set.Ioo (h a) (h b) := ⟨by linarith, by linarith⟩
    obtain ⟨μ, hμ, hμ0⟩ := intermediate_value_Ioo hab hcont h0
    exact ⟨μ, hμ, sub_eq_zero.mp hμ0⟩
  · rw [hpow] at hha hhb
    have h0 : (0 : ℝ) ∈ Set.Ioo (h b) (h a) := ⟨by linarith, by linarith⟩
    obtain ⟨μ, hμ, hμ0⟩ := intermediate_value_Ioo' hab hcont h0
    exact ⟨μ, hμ, sub_eq_zero.mp hμ0⟩

/-- The `(k + 1)`-th positive root of `tan μ = μ`, lying in `((k + 1)π, (k + 1)π + π/2)`. -/
noncomputable def muRoot (k : ℕ) : ℝ := (exists_muRoot k).choose

lemma muRoot_gt (k : ℕ) : ((k + 1 : ℕ) : ℝ) * Real.pi < muRoot k :=
  (exists_muRoot k).choose_spec.1.1

lemma muRoot_lt (k : ℕ) : muRoot k < ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 :=
  (exists_muRoot k).choose_spec.1.2

lemma muRoot_pos (k : ℕ) : 0 < muRoot k :=
  lt_trans (by positivity) (muRoot_gt k)

lemma muRoot_gt_one (k : ℕ) : 1 < muRoot k := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith [muRoot_gt k, Real.pi_gt_three]

lemma muRoot_eq (k : ℕ) : Real.sin (muRoot k) = muRoot k * Real.cos (muRoot k) :=
  (exists_muRoot k).choose_spec.2

lemma muRoot_strictMono : StrictMono muRoot :=
  strictMono_nat_of_lt_succ fun k => by
    have h1 := muRoot_lt k
    have h2 := muRoot_gt (k + 1)
    push_cast at h1 h2
    linarith [Real.pi_pos]

lemma muRoot_tendsto : Tendsto muRoot atTop atTop :=
  tendsto_atTop_mono (fun k => (muRoot_gt k).le) <| by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
    exact h1.congr fun k => by push_cast; ring

/-- Key positivity for ground state: `sin t - t cos t > 0` for all `t ∈ (0, muRoot 0)`. -/
lemma sin_sub_mul_cos_pos_of_lt_muRoot0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < muRoot 0) :
    0 < Real.sin t - t * Real.cos t := by
  let h : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hd : ∀ s : ℝ, HasDerivAt h (s * Real.sin s) s := fun s => by
    have h1 : HasDerivAt (fun x => Real.sin x - x * Real.cos x)
        (Real.cos s - (1 * Real.cos s + s * (-Real.sin s))) s :=
      (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s))
    exact h1.congr_deriv (by ring)
  by_cases hle : t ≤ Real.pi
  · have hmono : StrictMonoOn h (Set.Icc 0 Real.pi) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by fun_prop) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]
        exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
    have h0 : h 0 = 0 := by dsimp [h]; simp
    have hlt := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, hle⟩ ht0
    linarith
  · push Not at hle
    have hμ_lt : muRoot 0 < 2 * Real.pi := by
      have := muRoot_lt 0; push_cast at this; linarith [Real.pi_pos]
    have hanti : StrictAntiOn h (Set.Icc Real.pi (muRoot 0)) :=
      strictAntiOn_of_deriv_neg (convex_Icc Real.pi (muRoot 0)) (by fun_prop) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hd s).deriv]
        have hsin_neg : Real.sin s < 0 := by
          have hpos : Real.sin (s - Real.pi) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
          have hshift : Real.sin s = -Real.sin (s - Real.pi) := by
            conv_lhs => rw [show s = (s - Real.pi) + Real.pi by ring]
            rw [Real.sin_add_pi]
          linarith
        exact mul_neg_of_pos_of_neg (lt_trans Real.pi_pos hs.1) hsin_neg
    have hμ0 : h (muRoot 0) = 0 := sub_eq_zero.mpr (muRoot_eq 0)
    have hπ_lt : Real.pi < muRoot 0 := by simpa using muRoot_gt 0
    have hlt := hanti ⟨hle.le, ht1.le⟩ ⟨hπ_lt.le, le_rfl⟩ ht1
    linarith

/-! ### Elementary MVT Bounds & Radial Eigenfunctions `gFun`, `dgFun`, `ψRad` -/

private lemma abs_sin_sub_mul_cos_le {s : ℝ} (hs : 0 ≤ s) :
    |Real.sin s - s * Real.cos s| ≤ s ^ 3 / 3 := by
  have h1 : ∀ x : ℝ, 0 ≤ x → Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := fun x hx => by
    let F : ℝ → ℝ := fun t => t ^ 3 / 3 - (Real.sin t - t * Real.cos t)
    have hd : ∀ t : ℝ, HasDerivAt F (t * (t - Real.sin t)) t := fun t => by
      have h' := (((hasDerivAt_id t).pow 3).div_const 3).sub
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)))
      exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hmono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ici] at ht; rw [(hd t).deriv]
          exact mul_nonneg ht.le (sub_nonneg.mpr (Real.sin_le ht.le))
    have h0 : F 0 = 0 := by dsimp [F]; simp
    have hge := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    rw [h0] at hge; dsimp [F] at hge; linarith
  have h2 : ∀ x : ℝ, 0 ≤ x → -(x ^ 3 / 3) ≤ Real.sin x - x * Real.cos x := fun x hx => by
    let G : ℝ → ℝ := fun t => t ^ 3 / 3 + (Real.sin t - t * Real.cos t)
    have hd : ∀ t : ℝ, HasDerivAt G (t * (t + Real.sin t)) t := fun t => by
      have h' := (((hasDerivAt_id t).pow 3).div_const 3).add
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)))
      exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hmono : MonotoneOn G (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ici] at ht; rw [(hd t).deriv]
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have habs : |Real.sin t| ≤ t := by
            have := Real.abs_sin_le_abs (x := t); rwa [abs_of_pos ht_pos] at this
          exact mul_nonneg ht_pos.le (by linarith [(abs_le.mp habs).1])
    have h0 : G 0 = 0 := by dsimp [G]; simp
    have hge := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    rw [h0] at hge; dsimp [G] at hge; linarith
  exact abs_le.mpr ⟨h2 s hs, h1 s hs⟩

private lemma abs_num_gRad'_le {s : ℝ} (hs : 0 ≤ s) :
    |(s ^ 2 - 3) * Real.sin s + 3 * s * Real.cos s| ≤ s ^ 5 / 15 := by
  let N : ℝ → ℝ := fun t => (t ^ 2 - 3) * Real.sin t + 3 * t * Real.cos t
  have hdN : ∀ t : ℝ, HasDerivAt N (-t * (Real.sin t - t * Real.cos t)) t := fun t => by
    have h' := ((((hasDerivAt_id t).pow 2).sub_const 3).mul (Real.hasDerivAt_sin t)).add
      (((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cos t))
    exact h'.congr_deriv (by simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]; ring)
  have h1 : N s ≤ s ^ 5 / 15 := by
    let F : ℝ → ℝ := fun t => t ^ 5 / 15 - N t
    have hdF : ∀ t : ℝ, HasDerivAt F (t ^ 4 / 3 + t * (Real.sin t - t * Real.cos t)) t := fun t => by
      have h' := (((hasDerivAt_id t).pow 5).div_const 15).sub (hdN t)
      exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hmono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ => (hdF t).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ici] at ht; rw [(hdF t).deriv]
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have hb := (abs_le.mp (abs_sin_sub_mul_cos_le ht_pos.le)).1
          have hmul := mul_le_mul_of_nonneg_left hb ht_pos.le
          linarith
    have h0 : F 0 = 0 := by dsimp [F, N]; simp
    have hge := hmono (Set.mem_Ici.mpr le_rfl) hs hs
    rw [h0] at hge; dsimp [F] at hge; linarith
  have h2 : -(s ^ 5 / 15) ≤ N s := by
    let G : ℝ → ℝ := fun t => t ^ 5 / 15 + N t
    have hdG : ∀ t : ℝ, HasDerivAt G (t ^ 4 / 3 - t * (Real.sin t - t * Real.cos t)) t := fun t => by
      have h' := (((hasDerivAt_id t).pow 5).div_const 15).add (hdN t)
      exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hmono : MonotoneOn G (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ => (hdG t).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ici] at ht; rw [(hdG t).deriv]
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have hb := (abs_le.mp (abs_sin_sub_mul_cos_le ht_pos.le)).2
          have hmul := mul_le_mul_of_nonneg_left hb ht_pos.le
          linarith
    have h0 : G 0 = 0 := by dsimp [G, N]; simp
    have hge := hmono (Set.mem_Ici.mpr le_rfl) hs hs
    rw [h0] at hge; dsimp [G] at hge; linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- Lower bound `sin s - s cos s ≥ s^3 / 6` for `s ∈ [0, 1]`. -/
lemma sin_sub_mul_cos_ge_of_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 3 / 6 ≤ Real.sin s - s * Real.cos s := by
  have hsin_lb : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht => by
    have hcos_lb : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu => by
      let C : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2)
      have hdC : ∀ y : ℝ, HasDerivAt C (y - Real.sin y) y := fun y => by
        have h' := (Real.hasDerivAt_cos y).sub ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2))
        exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun y _ => (hdC y).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [interior_Ici] at hy; rw [(hdC y).deriv]; exact sub_nonneg.mpr (Real.sin_le (Set.mem_Ioi.mp hy).le)
      have hge := hm (Set.mem_Ici.mpr le_rfl) hu hu
      dsimp [C] at hge; simp at hge; linarith
    let S : ℝ → ℝ := fun y => Real.sin y - (y - y ^ 3 / 6)
    have hdS : ∀ y : ℝ, HasDerivAt S (Real.cos y - (1 - y ^ 2 / 2)) y := fun y => by
      have h' := (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6))
      exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun y _ => (hdS y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Ici] at hy; rw [(hdS y).deriv]; linarith [hcos_lb y (Set.mem_Ioi.mp hy).le]
    have hge := hm (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [S] at hge; simp at hge; linarith
  let H : ℝ → ℝ := fun t => (Real.sin t - t * Real.cos t) - t ^ 3 / 6
  have hdH : ∀ t : ℝ, HasDerivAt H (t * (Real.sin t - t / 2)) t := fun t => by
    have h' := ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).sub
      (((hasDerivAt_id t).pow 3).div_const 6)
    exact h'.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (by fun_prop)
    (fun t _ => (hdH t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Icc] at ht; rw [(hdH t).deriv]
      have hlb := hsin_lb t ht.1.le
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hsq : t ^ 3 / 6 ≤ t / 2 := by nlinarith [ht.1]
      exact mul_nonneg ht.1.le (by linarith)
  have hge := hm ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  dsimp [H] at hge; simp at hge; linarith

/-- Radial profile `gRad μ r = (sin(μr) - μr cos(μr)) / r^3`. -/
noncomputable def gRad (μ r : ℝ) : ℝ :=
  (Real.sin (μ * r) - μ * r * Real.cos (μ * r)) / r ^ 3

/-- Helper radial function `qRad μ r = gRad'(μ, r) / r = ((μ²r² - 3) sin(μr) + 3μr cos(μr)) / r^5`. -/
noncomputable def qRad (μ r : ℝ) : ℝ :=
  ((μ ^ 2 * r ^ 2 - 3) * Real.sin (μ * r) + 3 * μ * r * Real.cos (μ * r)) / r ^ 5

private lemma hasDerivAt_gRad (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (gRad μ) (r * qRad μ r) r := by
  have hnum : HasDerivAt (fun t => Real.sin (μ * t) - μ * t * Real.cos (μ * t))
      (μ ^ 2 * r * Real.sin (μ * r)) r := by
    have h1 : HasDerivAt (fun t => μ * t) μ r := ((hasDerivAt_id r).const_mul μ).congr_deriv (by simp)
    have h2 := (Real.hasDerivAt_sin (μ * r)).comp r h1
    have h3 := h1.mul ((Real.hasDerivAt_cos (μ * r)).comp r h1)
    exact (h2.sub h3).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hden : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r :=
    ((hasDerivAt_id r).pow 3).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hq := hnum.div hden (pow_ne_zero 3 hr)
  refine hq.congr_deriv ?_
  unfold qRad; field_simp [hr]; ring

private lemma hasDerivAt_qRad (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (qRad μ) ((-μ ^ 2 * gRad μ r - 5 * qRad μ r) / r) r := by
  have hnum : HasDerivAt
      (fun t => (μ ^ 2 * t ^ 2 - 3) * Real.sin (μ * t) + 3 * μ * t * Real.cos (μ * t))
      (-μ ^ 2 * r * (Real.sin (μ * r) - μ * r * Real.cos (μ * r))) r := by
    have hlin : HasDerivAt (fun t => μ * t) μ r := ((hasDerivAt_id r).const_mul μ).congr_deriv (by simp)
    have hp : HasDerivAt (fun t => μ ^ 2 * t ^ 2 - 3) (2 * μ ^ 2 * r) r :=
      ((((hasDerivAt_id r).pow 2).const_mul (μ ^ 2)).sub_const 3).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have h1 := hp.mul ((Real.hasDerivAt_sin (μ * r)).comp r hlin)
    have h2 := ((hasDerivAt_id r).const_mul (3 * μ)).mul ((Real.hasDerivAt_cos (μ * r)).comp r hlin)
    exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply, id_eq]; ring)
  have hden : HasDerivAt (fun t : ℝ => t ^ 5) (5 * r ^ 4) r :=
    ((hasDerivAt_id r).pow 5).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hq := hnum.div hden (pow_ne_zero 5 hr)
  refine hq.congr_deriv ?_
  unfold gRad qRad; field_simp [hr]

private lemma abs_gRad_le {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    |gRad μ r| ≤ μ ^ 3 / 3 := by
  unfold gRad
  rw [abs_div, abs_of_pos (pow_pos hr 3), div_le_iff₀ (pow_pos hr 3)]
  have h := abs_sin_sub_mul_cos_le (mul_nonneg hμ.le hr.le)
  have : (μ * r) ^ 3 / 3 = μ ^ 3 / 3 * r ^ 3 := by ring
  linarith

private lemma abs_qRad_le {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    |qRad μ r| ≤ μ ^ 5 / 15 := by
  unfold qRad
  rw [abs_div, abs_of_pos (pow_pos hr 5), div_le_iff₀ (pow_pos hr 5)]
  have h := abs_num_gRad'_le (mul_nonneg hμ.le hr.le)
  have h1 : (μ ^ 2 * r ^ 2 - 3) * Real.sin (μ * r) + 3 * μ * r * Real.cos (μ * r) =
      ((μ * r) ^ 2 - 3) * Real.sin (μ * r) + 3 * (μ * r) * Real.cos (μ * r) := by ring
  have h2 : (μ * r) ^ 5 / 15 = μ ^ 5 / 15 * r ^ 5 := by ring
  rw [h1]; linarith

private lemma gRad_contDiffAt (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gRad μ) r := by
  unfold gRad
  exact (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).sub
    ((contDiff_const.mul contDiff_id).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).contDiffAt).div
    (contDiff_id.pow 3).contDiffAt (pow_ne_zero 3 hr)

private lemma qRad_contDiffAt (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (qRad μ) r := by
  unfold qRad
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun t => (μ ^ 2 * t ^ 2 - 3) * Real.sin (μ * t) + 3 * μ * t * Real.cos (μ * t)) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (((contDiff_const.mul contDiff_id)).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  exact hnum.contDiffAt.div (contDiff_id.pow 5).contDiffAt (pow_ne_zero 5 hr)

/-- 5D unnormalized radial eigenfunction `gFun μ x` and its partial derivatives `dgFun μ j x`. -/
noncomputable def gFun (μ : ℝ) (x : EN 5) : ℝ :=
  if x = 0 then μ ^ 3 / 3 else gRad μ ‖x‖

noncomputable def dgFun (μ : ℝ) (j : Fin 5) (x : EN 5) : ℝ :=
  if x = 0 then 0 else qRad μ ‖x‖ * x j

private lemma gFun_contDiffAt {μ : ℝ} {x : EN 5} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gFun μ) x := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => gRad μ ‖y‖) x :=
    (gRad_contDiffAt μ (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm_EN5 hx)
  exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => if_neg hy)

private lemma dgFun_contDiffAt {μ : ℝ} (j : Fin 5) {x : EN 5} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dgFun μ j) x := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => qRad μ ‖y‖ * y j) x :=
    ((qRad_contDiffAt μ (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm_EN5 hx)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => if_neg hy)

private lemma hasDerivAt_gFun_line (μ : ℝ) (j : Fin 5) {x : EN 5} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ => gFun μ (x + s • EuclideanSpace.single j (1 : ℝ))) (dgFun μ j x) 0 := by
  have hev : (fun s : ℝ => gFun μ (x + s • EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun s => gRad μ ‖x + s • EuclideanSpace.single j (1 : ℝ)‖ := by
    have hcont : Continuous (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ)) := by fun_prop
    have hmem : {s : ℝ | x + s • EuclideanSpace.single j (1 : ℝ) ≠ 0} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using hx))
    exact Filter.eventually_of_mem hmem fun s hs => if_neg hs
  have hcomp :=
    (by simpa using hasDerivAt_gRad μ (norm_ne_zero_iff.mpr hx) :
      HasDerivAt (gRad μ) (‖x‖ * qRad μ ‖x‖) ‖x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖).comp
      (0 : ℝ) (hasDerivAt_norm_line hx j)
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold dgFun; rw [if_neg hx]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

private lemma pderiv_gFun_eq (μ : ℝ) (j : Fin 5) {x : EN 5} (hx : x ≠ 0) :
    pderiv j (gFun μ) x = dgFun μ j x := by
  have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hfd0 : HasFDerivAt (gFun μ) (fderiv ℝ (gFun μ) x)
      (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using ((gFun_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
  exact h1.unique (hasDerivAt_gFun_line μ j hx)

private lemma hasDerivAt_dgFun_line (μ : ℝ) (j : Fin 5) {x : EN 5} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ => dgFun μ j (x + s • EuclideanSpace.single j (1 : ℝ)))
      (((-μ ^ 2 * gRad μ ‖x‖ - 5 * qRad μ ‖x‖) / ‖x‖ ^ 2) * (x j) ^ 2 + qRad μ ‖x‖) 0 := by
  have hev : (fun s : ℝ => dgFun μ j (x + s • EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun s => qRad μ ‖x + s • EuclideanSpace.single j (1 : ℝ)‖ * (x + s • EuclideanSpace.single j (1 : ℝ)) j := by
    have hcont : Continuous (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ)) := by fun_prop
    have hmem : {s : ℝ | x + s • EuclideanSpace.single j (1 : ℝ) ≠ 0} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using hx))
    exact Filter.eventually_of_mem hmem fun s hs => if_neg hs
  have hq_d :=
    (by simpa using hasDerivAt_qRad μ (norm_ne_zero_iff.mpr hx) :
      HasDerivAt (qRad μ) ((-μ ^ 2 * gRad μ ‖x‖ - 5 * qRad μ ‖x‖) / ‖x‖)
        ‖x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)‖).comp (0 : ℝ) (hasDerivAt_norm_line hx j)
  have hx_d : HasDerivAt (fun s : ℝ => (x + s • EuclideanSpace.single j (1 : ℝ)) j) 1 0 := by
    have heq : (fun s : ℝ => (x + s • EuclideanSpace.single j (1 : ℝ)) j) = fun s => x j + s := by
      ext s; simp [PiLp.add_apply, PiLp.smul_apply]
    rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
  have hmul := hq_d.mul hx_d
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [Function.comp_apply, zero_smul, add_zero, mul_one]
  field_simp [hnx]

/-- Exact 5D radial Laplacian identity away from `0`: `∑ j, ∂_j (dgFun μ j) x = -μ² gFun μ x`. -/
private lemma sum_pderiv_dgFun_eq (μ : ℝ) {x : EN 5} (hx : x ≠ 0) :
    ∑ j : Fin 5, pderiv j (dgFun μ j) x = -μ ^ 2 * gFun μ x := by
  have hterm : ∀ j : Fin 5, pderiv j (dgFun μ j) x =
      ((-μ ^ 2 * gRad μ ‖x‖ - 5 * qRad μ ‖x‖) / ‖x‖ ^ 2) * (x j) ^ 2 + qRad μ ‖x‖ := fun j => by
    have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd0 : HasFDerivAt (dgFun μ j) (fderiv ℝ (dgFun μ j) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using ((dgFun_contDiffAt j hx).differentiableAt (by simp)).hasFDerivAt
    have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
    exact h1.unique (hasDerivAt_dgFun_line μ j hx)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ j : Fin 5, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  unfold gFun; rw [if_neg hx]; ring

private lemma abs_gFun_le {μ : ℝ} (hμ : 0 < μ) (x : EN 5) : |gFun μ x| ≤ μ ^ 3 / 3 := by
  unfold gFun; split_ifs with hx
  · rw [abs_of_pos (by positivity)]
  · exact abs_gRad_le hμ (norm_pos_iff.mpr hx)

private lemma abs_dgFun_le {μ : ℝ} (hμ : 0 < μ) (j : Fin 5) {x : EN 5} (hx : x ∈ B5) :
    |dgFun μ j x| ≤ μ ^ 5 / 15 := by
  unfold dgFun; split_ifs with h0
  · rw [abs_zero]; positivity
  · rw [abs_mul]
    have h1 := abs_qRad_le hμ (norm_pos_iff.mpr h0)
    have hx1 : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hx
    have h2 : |x j| ≤ 1 := (abs_coord_le_norm x j).trans hx1.le
    calc |qRad μ ‖x‖| * |x j| ≤ (μ ^ 5 / 15) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = μ ^ 5 / 15 := mul_one _

private lemma gFun_memLp {μ : ℝ} (hμ : 0 < μ) : MemLp (gFun μ) 2 μB := by
  have hcont : ContinuousOn (gFun μ) ({(0 : EN 5)}ᶜ) := fun x hx =>
    (gFun_contDiffAt hx).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (gFun μ) μB := by
    have hm : AEStronglyMeasurable (gFun μ) (μB.restrict ({(0 : EN 5)}ᶜ)) :=
      (hcont.aestronglyMeasurable isOpen_ne.measurableSet).mono_measure
        (Measure.restrict_mono_measure Measure.restrict_le_self ({(0 : EN 5)}ᶜ))
    have hres : μB.restrict ({(0 : EN 5)}ᶜ) = μB := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      have h0 : μB {(0 : EN 5)} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton _)
      exact ae_iff.mpr (by simp [h0])
    rwa [hres] at hm
  exact MemLp.of_bound hmeas (μ ^ 3 / 3) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_gFun_le hμ x)

private lemma dgFun_memLp {μ : ℝ} (hμ : 0 < μ) (j : Fin 5) : MemLp (dgFun μ j) 2 μB := by
  have hcont : ContinuousOn (dgFun μ j) ({(0 : EN 5)}ᶜ) := fun x hx =>
    (dgFun_contDiffAt j hx).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (dgFun μ j) μB := by
    have hm : AEStronglyMeasurable (dgFun μ j) (μB.restrict ({(0 : EN 5)}ᶜ)) :=
      (hcont.aestronglyMeasurable isOpen_ne.measurableSet).mono_measure
        (Measure.restrict_mono_measure Measure.restrict_le_self ({(0 : EN 5)}ᶜ))
    have hres : μB.restrict ({(0 : EN 5)}ᶜ) = μB := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      have h0 : μB {(0 : EN 5)} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton _)
      exact ae_iff.mpr (by simp [h0])
    rwa [hres] at hm
  exact MemLp.of_bound hmeas (μ ^ 5 / 15)
    ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact abs_dgFun_le hμ j hx))

/-- `L²(B5)` lift of `gFun (muRoot k)` and its partial derivatives `dgFun (muRoot k) j`. -/
noncomputable def gL2 (k : ℕ) : L2B := (gFun_memLp (muRoot_pos k)).toLp (gFun (muRoot k))

noncomputable def dgL2 (k : ℕ) (j : Fin 5) : L2B :=
  (dgFun_memLp (muRoot_pos k) j).toLp (dgFun (muRoot k) j)

lemma gL2_coeFn (k : ℕ) : (gL2 k : EN 5 → ℝ) =ᵐ[μB] gFun (muRoot k) :=
  (gFun_memLp (muRoot_pos k)).coeFn_toLp

lemma dgL2_coeFn (k : ℕ) (j : Fin 5) : (dgL2 k j : EN 5 → ℝ) =ᵐ[μB] dgFun (muRoot k) j :=
  (dgFun_memLp (muRoot_pos k) j).coeFn_toLp

/-- `dgL2 k` is the weak gradient of `gL2 k` on `B5` (proved via 5D origin cutoff `originCut η`, `η → 0`). -/
lemma gL2_hasWeakGradOn (k : ℕ) : HasWeakGradOn B5 (gL2 k) (dgL2 k) := by
  intro j φ hφ
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hL : ∫ x in B5, (dgL2 k j : EN 5 → ℝ) x * φ x = ∫ x in B5, dgFun μ j x * φ x :=
    integral_congr_ae ((dgL2_coeFn k j).mono fun x hx => by dsimp only; rw [hx])
  have hR : ∫ x in B5, (gL2 k : EN 5 → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      ∫ x in B5, gFun μ x * pderiv j φ x :=
    integral_congr_ae ((gL2_coeFn k).mono fun x hx => by dsimp only [pderiv]; rw [hx])
  rw [hL, hR]
  -- Show `|∫ dgFun * φ + ∫ gFun * pderiv j φ| < ε` for all `ε > 0` using `ψ_η = originCut η * φ`!
  have hbd_φ : ∃ Mφ : ℝ, 0 < Mφ ∧ ∀ x : EN 5, |φ x| ≤ Mφ ∧ |pderiv j φ x| ≤ Mφ := by
    obtain ⟨M1, hM1⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    obtain ⟨M2, hM2⟩ := (hasCompactSupport_pderiv hφ.2.1 j).exists_bound_of_continuousOn
      (contDiff_pderiv hφ.1 j).continuous.continuousOn
    refine ⟨max (max M1 M2) 1, by positivity, fun x => ⟨?_, ?_⟩⟩
    · by_cases hx : x ∈ tsupport φ
      · exact (Real.norm_eq_abs _ ▸ hM1 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        rw [h0, abs_zero]; positivity
    · by_cases hx : x ∈ tsupport (pderiv j φ)
      · exact (Real.norm_eq_abs _ ▸ hM2 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        rw [h0, abs_zero]; positivity
  obtain ⟨Mφ, hMφ, hφ_le⟩ := hbd_φ
  have hsmall : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      |(∫ x in B5, dgFun μ j x * φ x) + (∫ x in B5, gFun μ x * pderiv j φ x)| ≤
      (ω4 * (32 / 5) * (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ + μ ^ 3 / 3 * Mφ * Mstep)) * η ^ 4 := by
    intro η hη hη4
    let ψ : EN 5 → ℝ := fun x => originCut η x * φ x
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (originCut_contDiff hη).mul hφ.1
    have hψ_cs : HasCompactSupport ψ := hφ.2.1.mul_left
    have hψ_supp_sub : tsupport ψ ⊆ B5 ∩ {x : EN 5 | η ≤ ‖x‖} := by
      have hsub1 : tsupport ψ ⊆ tsupport φ ∩ {x : EN 5 | η ≤ ‖x‖} :=
        closure_minimal (fun x hx => ⟨subset_tsupport φ fun h0 => hx (by simp [ψ, h0]), by
          show η ≤ ‖x‖; by_contra hlt; push Not at hlt
          exact hx (by dsimp [ψ]; rw [originCut_eq_zero hη hlt.le, zero_mul])⟩)
          (isClosed_closure.inter (isClosed_le continuous_const continuous_norm))
      exact hsub1.trans fun x hx => ⟨hφ.2.2 hx.1, hx.2⟩
    have hψ_ne0 : ∀ x ∈ tsupport ψ, x ≠ 0 := fun x hx h0 => by
      have hle : η ≤ ‖x‖ := (hψ_supp_sub hx).2; rw [h0, norm_zero] at hle; linarith
    have hibp := ibp_compact j hψ_cd hψ_cs
      (fun x hx => (gFun_contDiffAt (hψ_ne0 x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (dgFun_contDiffAt j (hψ_ne0 x hx)).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_gFun_line μ j (hψ_ne0 x hx))
    have hB5_eq : ∀ (F : EN 5 → ℝ), (∀ x ∉ B5, F x = 0) → ∫ x in B5, F x = ∫ x : EN 5, F x :=
      fun F hF => setIntegral_eq_integral_of_forall_compl_eq_zero hF
    have h1 : ∫ x in B5, dgFun μ j x * ψ x = ∫ x : EN 5, dgFun μ j x * ψ x :=
      hB5_eq _ fun x hx => by
        have h0 : ψ x = 0 := by by_contra hne; exact hx (hψ_supp_sub (subset_tsupport ψ hne)).1
        rw [h0, mul_zero]
    have h2 : ∫ x in B5, gFun μ x * pderiv j ψ x = ∫ x : EN 5, gFun μ x * pderiv j ψ x :=
      hB5_eq _ fun x hx => by
        have h0 : pderiv j ψ x = 0 := by
          by_contra hne; exact hx (hψ_supp_sub (tsupport_pderiv_subset j (subset_tsupport _ hne))).1
        rw [h0, mul_zero]
    have hsum_ψ : (∫ x in B5, dgFun μ j x * ψ x) + (∫ x in B5, gFun μ x * pderiv j ψ x) = 0 := by
      rw [h1, h2, hibp]; ring
    have hpderiv_ψ : ∀ x : EN 5, pderiv j ψ x =
        pderiv j (originCut η) x * φ x + originCut η x * pderiv j φ x := fun x => by
      have hd : HasFDerivAt ψ _ x := ((originCut_contDiff hη).differentiable (by simp) x).hasFDerivAt.mul
        (hφ.1.differentiable (by simp) x).hasFDerivAt
      unfold pderiv; rw [hd.fderiv]; simp; ring
    have hMs := Mstep_pos
    have hi_dgφ : IntegrableOn (fun x => dgFun μ j x * φ x) B5 volume :=
      integrableOn_mul_bdd ((dgFun_memLp hμ j).integrable one_le_two) hφ.1.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hφ_le x).1)
    have hi_dgψ : IntegrableOn (fun x => dgFun μ j x * ψ x) B5 volume :=
      integrableOn_mul_bdd ((dgFun_memLp hμ j).integrable one_le_two) hψ_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]; dsimp [ψ]; rw [abs_mul]
          calc |originCut η x| * |φ x| ≤ 1 * Mφ := mul_le_mul
                (by rw [abs_of_nonneg (originCut_nonneg η x)]; exact originCut_le_one η x)
                (hφ_le x).1 (abs_nonneg _) zero_le_one
            _ = Mφ := one_mul _)
    have hi_gdφ : IntegrableOn (fun x => gFun μ x * pderiv j φ x) B5 volume :=
      integrableOn_mul_bdd ((gFun_memLp hμ).integrable one_le_two) (contDiff_pderiv hφ.1 j).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hφ_le x).2)
    have hi_gdψ : IntegrableOn (fun x => gFun μ x * pderiv j ψ x) B5 volume :=
      integrableOn_mul_bdd ((gFun_memLp hμ).integrable one_le_two) (contDiff_pderiv hψ_cd j).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, hpderiv_ψ x]
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul]; exact mul_le_mul (pderiv_originCut_bound hη j x).2 (hφ_le x).1 (abs_nonneg _) (by positivity))
            (by rw [abs_mul, abs_of_nonneg (originCut_nonneg η x)]; exact mul_le_mul (originCut_le_one η x) (hφ_le x).2 (abs_nonneg _) zero_le_one)))
    have hdiff_eq : (∫ x in B5, dgFun μ j x * φ x) + (∫ x in B5, gFun μ x * pderiv j φ x) =
        ∫ x in B5, ((1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
          gFun μ x * pderiv j (originCut η) x * φ x) := by
      have heq : (∫ x in B5, dgFun μ j x * φ x) + (∫ x in B5, gFun μ x * pderiv j φ x) =
          ((∫ x in B5, dgFun μ j x * φ x) - (∫ x in B5, dgFun μ j x * ψ x)) +
          ((∫ x in B5, gFun μ x * pderiv j φ x) - (∫ x in B5, gFun μ x * pderiv j ψ x)) := by linarith
      have hd1 : IntegrableOn (fun x => dgFun μ j x * φ x - dgFun μ j x * ψ x) B5 volume := hi_dgφ.sub hi_dgψ
      have hd2 : IntegrableOn (fun x => gFun μ x * pderiv j φ x - gFun μ x * pderiv j ψ x) B5 volume := hi_gdφ.sub hi_gdψ
      rw [heq, ← integral_sub hi_dgφ hi_dgψ, ← integral_sub hi_gdφ hi_gdψ, ← integral_add hd1 hd2]
      congr 1; ext x; dsimp [ψ]; rw [hpderiv_ψ x]; ring
    rw [hdiff_eq]
    have hball_sub : Metric.ball (0 : EN 5) (2 * η) ⊆ B5 := fun x hx => by
      simp only [B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
    let C : ℝ := μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ + μ ^ 3 / 3 * Mφ * Mstep
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hpt : ∀ x ∈ B5,
        |(1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
          gFun μ x * pderiv j (originCut η) x * φ x| ≤
        (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => C / η) x := by
      intro x hx
      by_cases h2 : ‖x‖ < 2 * η
      · have hmem : x ∈ Metric.ball (0 : EN 5) (2 * η) := by simpa [Metric.mem_ball, dist_zero_right] using h2
        rw [Set.indicator_of_mem hmem]
        have h1m : |1 - originCut η x| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [originCut_le_one η x])]; linarith [originCut_nonneg η x]
        have hη_le1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
        have ha : |(1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x)| ≤
            (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ) / η := by
          rw [abs_mul]
          calc |1 - originCut η x| * |dgFun μ j x * φ x + gFun μ x * pderiv j φ x|
              ≤ 1 * (|dgFun μ j x| * |φ x| + |gFun μ x| * |pderiv j φ x|) := by
                refine mul_le_mul h1m ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
                  (abs_nonneg _) zero_le_one
            _ ≤ μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ := by
                rw [one_mul]; exact add_le_add
                  (mul_le_mul (abs_dgFun_le hμ j hx) (hφ_le x).1 (abs_nonneg _) (by positivity))
                  (mul_le_mul (abs_gFun_le hμ x) (hφ_le x).2 (abs_nonneg _) (by positivity))
            _ ≤ (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ) * (1 / η) :=
                le_mul_of_one_le_right (by positivity) hη_le1
            _ = (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ) / η := by ring
        have hb : |gFun μ x * pderiv j (originCut η) x * φ x| ≤ (μ ^ 3 / 3 * Mφ * Mstep) / η := by
          rw [abs_mul, abs_mul]
          calc |gFun μ x| * |pderiv j (originCut η) x| * |φ x|
              ≤ (μ ^ 3 / 3) * (Mstep / η) * Mφ := mul_le_mul
                (mul_le_mul (abs_gFun_le hμ x) (pderiv_originCut_bound hη j x).2 (abs_nonneg _) (by positivity))
                (hφ_le x).1 (abs_nonneg _) (by positivity)
            _ = (μ ^ 3 / 3 * Mφ * Mstep) / η := by ring
        calc |(1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
                gFun μ x * pderiv j (originCut η) x * φ x|
            ≤ |(1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x)| +
              |gFun μ x * pderiv j (originCut η) x * φ x| := abs_sub _ _
          _ ≤ (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ) / η + (μ ^ 3 / 3 * Mφ * Mstep) / η := add_le_add ha hb
          _ = C / η := by dsimp [C]; ring
      · push Not at h2
        have hnot : x ∉ Metric.ball (0 : EN 5) (2 * η) := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using h2
        rw [Set.indicator_of_notMem hnot, originCut_eq_one hη h2, (pderiv_originCut_bound hη j x).1 (Or.inr h2)]
        simp
    have hball_int : ∫ x in B5, (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => C / η) x =
        (ω4 * (32 / 5) * C) * η ^ 4 := by
      rw [setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hball_sub]
      have hrad := integral_ball_radial (R := 2 * η) (by linarith) (by linarith) (fun _ => C / η)
      rw [hrad, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * η)]
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
      field_simp [hη.ne']; ring
    have hi_lhs : IntegrableOn (fun x => (1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
        gFun μ x * pderiv j (originCut η) x * φ x) B5 volume := by
      have hsum_int := (hi_dgφ.sub hi_dgψ).add (hi_gdφ.sub hi_gdψ)
      refine hsum_int.congr_fun (fun x _ => ?_) B5_measurable
      dsimp [ψ]; rw [hpderiv_ψ x]; ring
    have hi_rhs : IntegrableOn ((Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => C / η)) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
    calc |∫ x in B5, ((1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
            gFun μ x * pderiv j (originCut η) x * φ x)|
        ≤ ∫ x in B5, |(1 - originCut η x) * (dgFun μ j x * φ x + gFun μ x * pderiv j φ x) -
            gFun μ x * pderiv j (originCut η) x * φ x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in B5, (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => C / η) x :=
          integral_mono_ae hi_lhs.abs hi_rhs ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ hpt))
      _ = (ω4 * (32 / 5) * C) * η ^ 4 := hball_int
  have habs0 : |(∫ x in B5, dgFun μ j x * φ x) + (∫ x in B5, gFun μ x * pderiv j φ x)| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    rw [zero_add]
    let K : ℝ := ω4 * (32 / 5) * (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ + μ ^ 3 / 3 * Mφ * Mstep) + 1
    have hK : 0 < K := by dsimp [K]; have := ω4_pos; have := Mstep_pos; positivity
    let η : ℝ := min (1 / 8) (min 1 (ε / K))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min zero_lt_one (div_pos hε hK))
    have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hηε : η ≤ ε / K := (min_le_right _ _).trans (min_le_right _ _)
    have hpow4 : η ^ 4 ≤ η := by
      have hsq : η ^ 2 ≤ η := by nlinarith
      nlinarith [sq_nonneg η]
    have hK1 : K - 1 = ω4 * (32 / 5) * (μ ^ 5 / 15 * Mφ + μ ^ 3 / 3 * Mφ + μ ^ 3 / 3 * Mφ * Mstep) := by
      dsimp [K]; ring
    have hK1_nn : 0 ≤ K - 1 := by rw [hK1]; have := ω4_pos; have := Mstep_pos; positivity
    calc |(∫ x in B5, dgFun μ j x * φ x) + (∫ x in B5, gFun μ x * pderiv j φ x)|
        ≤ (K - 1) * η ^ 4 := by rw [hK1]; exact hsmall η hη_pos hη4
      _ ≤ K * η := by nlinarith [pow_nonneg hη_pos.le 4]
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hηε hK.le
      _ = ε := mul_div_cancel₀ ε hK.ne'
  linarith [abs_eq_zero.mp habs0]

lemma weakGrad_gL2 (k : ℕ) : weakGrad B5 (gL2 k) = dgL2 k :=
  weakGrad_eq_of_hasWeakGradOn (gL2_hasWeakGradOn k)

/-- `gL2 k ∈ InH01 B5` (approximated by smooth `originCut δ * bdryCut δ * gFun (muRoot k)` as `δ → 0`). -/
lemma gL2_mem_inH01 (k : ℕ) : InH01 B5 (gL2 k) := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  refine ⟨dgL2 k, gL2_hasWeakGradOn k, fun ε hε => ?_⟩
  -- Boundary Lipschitz bound: `|gRad μ r| ≤ (μ^5 / 15) * (1 - r)` for `r ∈ (0, 1]`.
  have hg_bdry : ∀ r : ℝ, 0 < r → r ≤ 1 → |gRad μ r| ≤ (μ ^ 5 / 15) * (1 - r) := by
    intro r hr0 hr1
    have h1 : gRad μ 1 = 0 := by unfold gRad; rw [mul_one, one_pow, div_one, muRoot_eq k, sub_self]
    have hmvt : ∀ t ∈ Set.Icc r 1, HasDerivAt (gRad μ) (t * qRad μ t) t := fun t ht =>
      hasDerivAt_gRad μ (lt_of_lt_of_le hr0 ht.1).ne'
    have hbd_d : ∀ t ∈ Set.Icc r 1, ‖t * qRad μ t‖ ≤ μ ^ 5 / 15 := fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hr0 ht.1)]
      calc t * |qRad μ t| ≤ 1 * (μ ^ 5 / 15) := mul_le_mul ht.2 (abs_qRad_le hμ (lt_of_lt_of_le hr0 ht.1))
            (abs_nonneg _) zero_le_one
        _ = μ ^ 5 / 15 := one_mul _
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hmvt t ht).hasDerivWithinAt) hbd_d (convex_Icc r 1) ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩
    rw [h1, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1)] at hlip
    exact hlip
  -- Error bound on the two shells `{‖x‖ < 2δ}` and `{1 - 2δ < ‖x‖ < 1}` is `≤ C_tot * δ`!
  let A0 : ℝ := μ ^ 3 / 3
  let A1 : ℝ := μ ^ 5 / 15
  let Cshell : ℝ := A0 ^ 2 + 5 * ((A1 + 2 * A1 * Mstep) ^ 2 + (A1 + A0 * Mstep) ^ 2)
  have hMs := Mstep_pos
  have hC_pos : 0 < 2 * ω4 * (32 / 5 + 1) * Cshell + 1 := by
    have := ω4_pos; positivity
  let δ : ℝ := min (1 / 8) (ε ^ 2 / (2 * ω4 * (32 / 5 + 1) * Cshell + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sq_pos_of_pos hε) hC_pos)
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  let φ : EN 5 → ℝ := fun x => originCut δ x * bdryCut δ x * gFun μ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) fun y hy => by
          dsimp [φ]; rw [originCut_eq_zero hδ_pos (show ‖y‖ < δ by simpa [Metric.mem_ball, dist_zero_right] using hy).le]; ring)
    · exact (((originCut_contDiff hδ_pos).contDiffAt).mul ((bdryCut_contDiff hδ_pos hδ4).contDiffAt)).mul
        (gFun_contDiffAt hx)
  have hφ_supp : tsupport φ ⊆ Metric.closedBall (0 : EN 5) (1 - δ) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hx (by dsimp [φ]; rw [bdryCut_eq_zero hδ_pos hgt.le]; ring)
  have hφ_test : IsTestFunOn B5 φ :=
    ⟨hφ_cd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN 5) (1 - δ))
      (subset_tsupport φ |>.trans hφ_supp),
      hφ_supp.trans fun x hx => by
        simp only [B5, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith⟩
  refine ⟨φ, hφ_test, ?_⟩
  -- Pointwise bounds on `|gFun μ x - φ x|^2` and `|dgFun μ j x - pderiv j φ x|^2` on `B5`!
  let S_in : Set (EN 5) := Metric.ball (0 : EN 5) (2 * δ)
  let S_out : Set (EN 5) := {x : EN 5 | 1 - 2 * δ < ‖x‖ ∧ ‖x‖ < 1}
  have hS_out_meas : MeasurableSet S_out :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hSin_sub : S_in ⊆ B5 := fun x hx => by
    simp only [S_in, B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
  have hSout_sub : S_out ⊆ B5 := fun x hx => by
    simp only [S_out, B5, Metric.mem_ball, dist_zero_right] at hx ⊢; exact hx.2
  have hvol_in : ∫ x in B5, S_in.indicator (fun _ => (1 : ℝ)) x = ω4 * (32 / 5) * δ ^ 5 := by
    rw [setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hSin_sub]
    have hr := integral_ball_radial (R := 2 * δ) (by linarith) (by linarith) (fun _ => (1 : ℝ))
    rw [hr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * δ)]
    simp only [mul_one, integral_pow]; norm_num; ring
  have hvol_out : ∫ x in B5, S_out.indicator (fun _ => (1 : ℝ)) x ≤ ω4 * (2 * δ) := by
    rw [setIntegral_indicator hS_out_meas, Set.inter_eq_right.mpr hSout_sub]
    have hr := integral_annulus_radial (a := 1 - 2 * δ) (b := 1) (by linarith) le_rfl (fun _ => (1 : ℝ))
    rw [hr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : 1 - 2 * δ ≤ 1)]
    have hle : ∫ r in (1 - 2 * δ)..1, r ^ 4 * 1 ≤ ∫ r in (1 - 2 * δ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (((continuous_pow 4).mul continuous_const).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun r hr => by
        rw [mul_one]; exact pow_le_one₀ (by linarith [hr.1]) hr.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    have hsub : 1 - (1 - 2 * δ) = 2 * δ := by ring
    rw [hsub] at hle
    exact mul_le_mul_of_nonneg_left hle ω4_pos.le
  -- Bound the `L²` value error
  have hu_err : ∫ x in B5, ((gL2 k : EN 5 → ℝ) x - φ x) ^ 2 ≤
      A0 ^ 2 * (ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ)) := by
    have hae : (fun x => ((gL2 k : EN 5 → ℝ) x - φ x) ^ 2) =ᵐ[μB] fun x => (gFun μ x - φ x) ^ 2 :=
      (gL2_coeFn k).mono fun x hx => by dsimp only; rw [hx]
    rw [integral_congr_ae hae]
    have hpt : ∀ x ∈ B5, (gFun μ x - φ x) ^ 2 ≤
        A0 ^ 2 * (S_in.indicator (fun _ => (1 : ℝ)) x + S_out.indicator (fun _ => (1 : ℝ)) x) := by
      intro x hx
      have hfactor : gFun μ x - φ x = (1 - originCut δ x * bdryCut δ x) * gFun μ x := by dsimp [φ]; ring
      have h01 : 0 ≤ 1 - originCut δ x * bdryCut δ x ∧ 1 - originCut δ x * bdryCut δ x ≤ 1 :=
        ⟨by nlinarith [originCut_le_one δ x, bdryCut_le_one δ x, originCut_nonneg δ x, bdryCut_nonneg δ x],
         by nlinarith [originCut_nonneg δ x, bdryCut_nonneg δ x]⟩
      by_cases h1 : ‖x‖ < 2 * δ
      · have hm : x ∈ S_in := by simpa [S_in, Metric.mem_ball, dist_zero_right] using h1
        rw [Set.indicator_of_mem hm, hfactor, mul_pow]
        have hsq : (gFun μ x) ^ 2 ≤ A0 ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (gFun μ x), show 0 ≤ A0 by positivity]) (abs_gFun_le hμ x)
        have hnn : 0 ≤ S_out.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hsq01 : (1 - originCut δ x * bdryCut δ x) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
        nlinarith [sq_nonneg (gFun μ x)]
      · by_cases h2 : 1 - 2 * δ < ‖x‖
        · have hx1 : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hx
          have hm : x ∈ S_out := ⟨h2, hx1⟩
          rw [Set.indicator_of_mem hm, hfactor, mul_pow]
          have hsq : (gFun μ x) ^ 2 ≤ A0 ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (gFun μ x), show 0 ≤ A0 by positivity]) (abs_gFun_le hμ x)
          have hnn : 0 ≤ S_in.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have hsq01 : (1 - originCut δ x * bdryCut δ x) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
          nlinarith [sq_nonneg (gFun μ x)]
        · push Not at h1 h2
          rw [hfactor, originCut_eq_one hδ_pos h1, bdryCut_eq_one hδ_pos h2]
          simp only [mul_one, sub_self, zero_mul, zero_pow two_ne_zero]
          have hnn1 : 0 ≤ S_in.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have hnn2 : 0 ≤ S_out.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          positivity
    have hiL : IntegrableOn (fun x => (gFun μ x - φ x) ^ 2) B5 volume :=
      ((gFun_memLp hμ).sub (MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable A0
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]; dsimp [φ]; rw [abs_mul, abs_mul,
            abs_of_nonneg (originCut_nonneg δ x), abs_of_nonneg (bdryCut_nonneg δ x)]
          calc originCut δ x * bdryCut δ x * |gFun μ x| ≤ 1 * 1 * A0 :=
                mul_le_mul (mul_le_mul (originCut_le_one δ x) (bdryCut_le_one δ x) (bdryCut_nonneg δ x) zero_le_one)
                  (abs_gFun_le hμ x) (abs_nonneg _) (by norm_num)
            _ = A0 := by ring))).integrable_sq
    have hi1 : IntegrableOn (S_in.indicator (fun _ => (1 : ℝ))) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
    have hi2 : IntegrableOn (S_out.indicator (fun _ => (1 : ℝ))) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator hS_out_meas
    calc ∫ x in B5, (gFun μ x - φ x) ^ 2
        ≤ ∫ x in B5, A0 ^ 2 * (S_in.indicator (fun _ => (1 : ℝ)) x + S_out.indicator (fun _ => (1 : ℝ)) x) :=
          integral_mono_ae hiL ((hi1.add hi2).const_mul (A0 ^ 2)) ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ hpt))
      _ = A0 ^ 2 * ((∫ x in B5, S_in.indicator (fun _ => (1 : ℝ)) x) + (∫ x in B5, S_out.indicator (fun _ => (1 : ℝ)) x)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ A0 ^ 2 * (ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hvol_in.le hvol_out) (sq_nonneg A0)
  -- Bound the gradient error for each `j : Fin 5`
  have hg_err : ∀ j : Fin 5,
      ∫ x in B5, ((dgL2 k j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 ≤
      ((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * (ω4 * (32 / 5) * δ ^ 5) +
      (A1 + 2 * A1 * Mstep) ^ 2 * (ω4 * (2 * δ)) := by
    intro j
    have hae : (fun x => ((dgL2 k j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) =ᵐ[μB]
        fun x => (dgFun μ j x - pderiv j φ x) ^ 2 :=
      (dgL2_coeFn k j).mono fun x hx => by dsimp only [pderiv]; rw [hx]
    rw [integral_congr_ae hae]
    have hpd_ne0 : ∀ x : EN 5, x ≠ 0 → pderiv j φ x =
        (pderiv j (originCut δ) x * bdryCut δ x + originCut δ x * pderiv j (bdryCut δ) x) * gFun μ x +
        originCut δ x * bdryCut δ x * dgFun μ j x := fun x hx => by
      have hd1 := ((originCut_contDiff hδ_pos).differentiable (by simp) x).hasFDerivAt.mul
        ((bdryCut_contDiff hδ_pos hδ4).differentiable (by simp) x).hasFDerivAt
      have hd2 : HasFDerivAt φ _ x := hd1.mul ((gFun_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
      have hgp : (fderiv ℝ (gFun μ) x) (EuclideanSpace.single j 1) = dgFun μ j x := pderiv_gFun_eq μ j hx
      unfold pderiv; rw [hd2.fderiv]; simp [hgp]; ring
    have hpt : ∀ x ∈ B5, (dgFun μ j x - pderiv j φ x) ^ 2 ≤
        ((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * S_in.indicator (fun _ => (1 : ℝ)) x +
        (A1 + 2 * A1 * Mstep) ^ 2 * S_out.indicator (fun _ => (1 : ℝ)) x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have hev : φ =ᶠ[𝓝 (0 : EN 5)] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)) fun y hy => by
            dsimp [φ]; rw [originCut_eq_zero hδ_pos (show ‖y‖ < δ by simpa [Metric.mem_ball, dist_zero_right] using hy).le]; ring
        have hpd0 : pderiv j φ 0 = 0 := by unfold pderiv; rw [hev.fderiv_eq, fderiv_const_apply]; simp
        rw [hpd0, show dgFun μ j 0 = 0 from if_pos rfl, sub_self, zero_pow two_ne_zero]
        have hnn1 : 0 ≤ S_in.indicator (fun _ => (1 : ℝ)) 0 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hnn2 : 0 ≤ S_out.indicator (fun _ => (1 : ℝ)) 0 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        positivity
      · have hpd := hpd_ne0 x hx0
        by_cases h1 : ‖x‖ < 2 * δ
        · have hm : x ∈ S_in := by simpa [S_in, Metric.mem_ball, dist_zero_right] using h1
          have hbdry1 : bdryCut δ x = 1 := bdryCut_eq_one hδ_pos (by linarith)
          have hbdry0 : pderiv j (bdryCut δ) x = 0 := (pderiv_bdryCut_bound hδ_pos hδ4 j x).1 (Or.inl (by linarith))
          rw [hbdry1, hbdry0] at hpd
          have hdiff : dgFun μ j x - pderiv j φ x =
              (1 - originCut δ x) * dgFun μ j x - pderiv j (originCut δ) x * gFun μ x := by rw [hpd]; ring
          have habs : |dgFun μ j x - pderiv j φ x| ≤ (A1 + A0 * Mstep) / δ := by
            rw [hdiff]
            have h1m : |1 - originCut δ x| ≤ 1 := by
              rw [abs_of_nonneg (by linarith [originCut_le_one δ x])]; linarith [originCut_nonneg δ x]
            have hδ1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
            calc |(1 - originCut δ x) * dgFun μ j x - pderiv j (originCut δ) x * gFun μ x|
                ≤ |(1 - originCut δ x) * dgFun μ j x| + |pderiv j (originCut δ) x * gFun μ x| := abs_sub _ _
              _ = |1 - originCut δ x| * |dgFun μ j x| + |pderiv j (originCut δ) x| * |gFun μ x| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * A1 + (Mstep / δ) * A0 := add_le_add
                  (mul_le_mul h1m (abs_dgFun_le hμ j hx) (abs_nonneg _) zero_le_one)
                  (mul_le_mul (pderiv_originCut_bound hδ_pos j x).2 (abs_gFun_le hμ x) (abs_nonneg _) (by positivity))
              _ ≤ A1 * (1 / δ) + (Mstep / δ) * A0 := by
                  rw [one_mul]; exact add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ A1) hδ1) le_rfl
              _ = (A1 + A0 * Mstep) / δ := by ring
          have hsq : (dgFun μ j x - pderiv j φ x) ^ 2 ≤ (A1 + A0 * Mstep) ^ 2 / δ ^ 2 := by
            rw [← sq_abs, ← div_pow]
            exact sq_le_sq' (by linarith [abs_nonneg (dgFun μ j x - pderiv j φ x),
              show 0 ≤ (A1 + A0 * Mstep) / δ by positivity]) habs
          rw [Set.indicator_of_mem hm, mul_one]
          have hnn2 : 0 ≤ S_out.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          linarith [mul_nonneg (sq_nonneg (A1 + 2 * A1 * Mstep)) hnn2]
        · push Not at h1
          have horig1 : originCut δ x = 1 := originCut_eq_one hδ_pos h1
          have horig0 : pderiv j (originCut δ) x = 0 := (pderiv_originCut_bound hδ_pos j x).1 (Or.inr h1)
          rw [horig1, horig0] at hpd
          by_cases h2 : 1 - 2 * δ < ‖x‖
          · have hx1 : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hx
            have hm : x ∈ S_out := ⟨h2, hx1⟩
            have hdiff : dgFun μ j x - pderiv j φ x =
                (1 - bdryCut δ x) * dgFun μ j x - pderiv j (bdryCut δ) x * gFun μ x := by rw [hpd]; ring
            have hg_small : |gFun μ x| ≤ 2 * A1 * δ := by
              unfold gFun; rw [if_neg hx0]
              calc |gRad μ ‖x‖| ≤ A1 * (1 - ‖x‖) := hg_bdry ‖x‖ (norm_pos_iff.mpr hx0) hx1.le
                _ ≤ A1 * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = 2 * A1 * δ := by ring
            have habs : |dgFun μ j x - pderiv j φ x| ≤ A1 + 2 * A1 * Mstep := by
              rw [hdiff]
              have h1m : |1 - bdryCut δ x| ≤ 1 := by
                rw [abs_of_nonneg (by linarith [bdryCut_le_one δ x])]; linarith [bdryCut_nonneg δ x]
              calc |(1 - bdryCut δ x) * dgFun μ j x - pderiv j (bdryCut δ) x * gFun μ x|
                  ≤ |(1 - bdryCut δ x) * dgFun μ j x| + |pderiv j (bdryCut δ) x * gFun μ x| := abs_sub _ _
                _ = |1 - bdryCut δ x| * |dgFun μ j x| + |pderiv j (bdryCut δ) x| * |gFun μ x| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * A1 + (Mstep / δ) * (2 * A1 * δ) := add_le_add
                    (mul_le_mul h1m (abs_dgFun_le hμ j hx) (abs_nonneg _) zero_le_one)
                    (mul_le_mul (pderiv_bdryCut_bound hδ_pos hδ4 j x).2 hg_small (abs_nonneg _) (by positivity))
                _ = A1 + 2 * A1 * Mstep := by field_simp [hδ_pos.ne']
            have hsq : (dgFun μ j x - pderiv j φ x) ^ 2 ≤ (A1 + 2 * A1 * Mstep) ^ 2 := by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (dgFun μ j x - pderiv j φ x),
                show 0 ≤ A1 + 2 * A1 * Mstep by positivity]) habs
            rw [Set.indicator_of_mem hm, mul_one]
            have hnn1 : 0 ≤ S_in.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
            linarith [mul_nonneg (div_nonneg (sq_nonneg (A1 + A0 * Mstep)) (sq_nonneg δ)) hnn1]
          · push Not at h2
            have hbdry1 : bdryCut δ x = 1 := bdryCut_eq_one hδ_pos h2
            have hbdry0 : pderiv j (bdryCut δ) x = 0 := (pderiv_bdryCut_bound hδ_pos hδ4 j x).1 (Or.inl h2)
            rw [hbdry1, hbdry0] at hpd
            have h0 : dgFun μ j x - pderiv j φ x = 0 := by rw [hpd]; ring
            rw [h0, zero_pow two_ne_zero]
            have hnn1 : 0 ≤ S_in.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
            have hnn2 : 0 ≤ S_out.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
            positivity
    have hiL : IntegrableOn (fun x => (dgFun μ j x - pderiv j φ x) ^ 2) B5 volume := by
      obtain ⟨Mp, hMp⟩ := (hasCompactSupport_pderiv hφ_test.2.1 j).exists_bound_of_continuousOn
        (contDiff_pderiv hφ_cd j).continuous.continuousOn
      have hpm : MemLp (pderiv j φ) 2 μB :=
        MemLp.of_bound (contDiff_pderiv hφ_cd j).continuous.aestronglyMeasurable (max Mp 0)
          (ae_of_all _ fun x => by
            by_cases hx : x ∈ tsupport (pderiv j φ)
            · exact (hMp x hx).trans (le_max_left _ _)
            · have h0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
              rw [h0, norm_zero]; exact le_max_right _ _)
      exact ((dgFun_memLp hμ j).sub hpm).integrable_sq
    have hi1 : IntegrableOn (S_in.indicator (fun _ => (1 : ℝ))) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
    have hi2 : IntegrableOn (S_out.indicator (fun _ => (1 : ℝ))) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator hS_out_meas
    calc ∫ x in B5, (dgFun μ j x - pderiv j φ x) ^ 2
        ≤ ∫ x in B5, (((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * S_in.indicator (fun _ => (1 : ℝ)) x +
            (A1 + 2 * A1 * Mstep) ^ 2 * S_out.indicator (fun _ => (1 : ℝ)) x) :=
          integral_mono_ae hiL ((hi1.const_mul _).add (hi2.const_mul _))
            ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ hpt))
      _ = ((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * (∫ x in B5, S_in.indicator (fun _ => (1 : ℝ)) x) +
          (A1 + 2 * A1 * Mstep) ^ 2 * (∫ x in B5, S_out.indicator (fun _ => (1 : ℝ)) x) := by
          rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ ((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * (ω4 * (32 / 5) * δ ^ 5) +
          (A1 + 2 * A1 * Mstep) ^ 2 * (ω4 * (2 * δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hvol_in.le (by positivity))
            (mul_le_mul_of_nonneg_left hvol_out (sq_nonneg _))
  -- Combine `hu_err` and `∑ j, hg_err j`
  have hsum_g := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hg_err j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_g
  have hδ1 : δ ≤ 1 := by linarith
  have hδ5 : δ ^ 5 ≤ δ := by
    calc δ ^ 5 = δ * δ ^ 4 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le hδ1) hδ_pos.le
      _ = δ := mul_one δ
  have hδ3 : δ ^ 3 ≤ δ := by
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le hδ1) hδ_pos.le
      _ = δ := mul_one δ
  have hdiv_eq : ((A1 + A0 * Mstep) ^ 2 / δ ^ 2) * (ω4 * (32 / 5) * δ ^ 5) =
      (A1 + A0 * Mstep) ^ 2 * (ω4 * (32 / 5)) * δ ^ 3 := by
    field_simp [hδ_pos.ne']
  rw [hdiv_eq] at hsum_g
  have hδ_le_eps : δ ≤ ε ^ 2 / (2 * ω4 * (32 / 5 + 1) * Cshell + 1) := min_le_right _ _
  have htot_le : A0 ^ 2 * (ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ)) +
      5 * ((A1 + A0 * Mstep) ^ 2 * (ω4 * (32 / 5)) * δ ^ 3 + (A1 + 2 * A1 * Mstep) ^ 2 * (ω4 * (2 * δ))) ≤
      (2 * ω4 * (32 / 5 + 1) * Cshell) * δ := by
    have hω := ω4_pos
    have hωδ : 0 ≤ ω4 * δ := mul_nonneg hω.le hδ_pos.le
    have hvol_le : ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ) ≤ (2 * ω4 * (32 / 5 + 1)) * δ := by
      have ha : ω4 * (32 / 5) * δ ^ 5 ≤ ω4 * (32 / 5) * δ := mul_le_mul_of_nonneg_left hδ5 (by positivity)
      have hdiff : (2 * ω4 * (32 / 5 + 1)) * δ - (ω4 * (32 / 5) * δ + ω4 * (2 * δ)) = (32 / 5) * (ω4 * δ) := by ring
      linarith only [ha, hdiff, hωδ]
    have h1 : A0 ^ 2 * (ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ)) ≤
        A0 ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) := mul_le_mul_of_nonneg_left hvol_le (sq_nonneg A0)
    have h2a : (A1 + A0 * Mstep) ^ 2 * (ω4 * (32 / 5)) * δ ^ 3 ≤
        (A1 + A0 * Mstep) ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) := by
      have h31 : (ω4 * (32 / 5)) * δ ^ 3 ≤ (2 * ω4 * (32 / 5 + 1)) * δ := by
        have h3a := mul_le_mul_of_nonneg_left hδ3 (by positivity : 0 ≤ ω4 * (32 / 5))
        have hdiff : (2 * ω4 * (32 / 5 + 1)) * δ - (ω4 * (32 / 5)) * δ = (42 / 5) * (ω4 * δ) := by ring
        linarith only [h3a, hdiff, hωδ]
      calc (A1 + A0 * Mstep) ^ 2 * (ω4 * (32 / 5)) * δ ^ 3
          = (A1 + A0 * Mstep) ^ 2 * ((ω4 * (32 / 5)) * δ ^ 3) := by ring
        _ ≤ (A1 + A0 * Mstep) ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) := mul_le_mul_of_nonneg_left h31 (sq_nonneg _)
    have h2b : (A1 + 2 * A1 * Mstep) ^ 2 * (ω4 * (2 * δ)) ≤
        (A1 + 2 * A1 * Mstep) ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hω hδ_pos]) (sq_nonneg _)
    calc A0 ^ 2 * (ω4 * (32 / 5) * δ ^ 5 + ω4 * (2 * δ)) +
          5 * ((A1 + A0 * Mstep) ^ 2 * (ω4 * (32 / 5)) * δ ^ 3 + (A1 + 2 * A1 * Mstep) ^ 2 * (ω4 * (2 * δ)))
        ≤ A0 ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) +
          5 * ((A1 + A0 * Mstep) ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ) +
               (A1 + 2 * A1 * Mstep) ^ 2 * ((2 * ω4 * (32 / 5 + 1)) * δ)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h2a h2b) (by norm_num))
      _ = (2 * ω4 * (32 / 5 + 1) * Cshell) * δ := by dsimp [Cshell]; ring
  have hstrict : (2 * ω4 * (32 / 5 + 1) * Cshell) * δ < ε ^ 2 := by
    calc (2 * ω4 * (32 / 5 + 1) * Cshell) * δ
        < (2 * ω4 * (32 / 5 + 1) * Cshell + 1) * δ := by linarith
      _ ≤ (2 * ω4 * (32 / 5 + 1) * Cshell + 1) * (ε ^ 2 / (2 * ω4 * (32 / 5 + 1) * Cshell + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le_eps hC_pos.le
      _ = ε ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
  simp only [Nat.cast_ofNat] at hsum_g
  linarith

/-- Weak eigenvalue equation for `gL2 k`: `dirichletInner B5 (gL2 k) v = (muRoot k)^2 * ⟨gL2 k, v⟩` for all `v ∈ H₀¹(B5)`. -/
lemma gL2_eigen_eq (k : ℕ) (v : L2B) (hv : InH01 B5 v) :
    dirichletInner B5 (gL2 k) v = (muRoot k) ^ 2 * @inner ℝ L2B _ (gL2 k) v := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  -- Step 1: prove for every test function `φ ∈ C_c^∞(B5)` via `originCut η * φ` and `ibp_compact`!
  have htest : ∀ φ : EN 5 → ℝ, IsTestFunOn B5 φ →
      ∑ j : Fin 5, (∫ x in B5, dgFun μ j x * pderiv j φ x) = μ ^ 2 * ∫ x in B5, gFun μ x * φ x := by
    intro φ hφ
    have hbd_φ : ∃ Mφ : ℝ, 0 < Mφ ∧ ∀ x : EN 5, |φ x| ≤ Mφ ∧ ∀ j : Fin 5, |pderiv j φ x| ≤ Mφ := by
      obtain ⟨M0, hM0⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
      have hexj : ∀ j : Fin 5, ∃ M : ℝ, ∀ x ∈ tsupport (pderiv j φ), ‖pderiv j φ x‖ ≤ M := fun j =>
        (hasCompactSupport_pderiv hφ.2.1 j).exists_bound_of_continuousOn
          (contDiff_pderiv hφ.1 j).continuous.continuousOn
      choose Mj hMj using hexj
      refine ⟨max (max M0 (∑ j : Fin 5, max (Mj j) 0)) 1, by positivity, fun x => ⟨?_, fun j => ?_⟩⟩
      · by_cases hx : x ∈ tsupport φ
        · exact (Real.norm_eq_abs _ ▸ hM0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
        · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          rw [h0, abs_zero]; positivity
      · by_cases hx : x ∈ tsupport (pderiv j φ)
        · have h1 : |pderiv j φ x| ≤ max (Mj j) 0 := (Real.norm_eq_abs _ ▸ hMj j x hx).trans (le_max_left _ _)
          have h2 : max (Mj j) 0 ≤ ∑ i : Fin 5, max (Mj i) 0 :=
            Finset.single_le_sum (f := fun i => max (Mj i) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
          exact h1.trans (h2.trans ((le_max_right _ _).trans (le_max_left _ _)))
        · have h0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          rw [h0, abs_zero]; positivity
    obtain ⟨Mφ, hMφ, hφ_le⟩ := hbd_φ
    have hsmall : ∀ η : ℝ, 0 < η → η < 1 / 4 →
        |(∑ j : Fin 5, ∫ x in B5, dgFun μ j x * pderiv j φ x) - μ ^ 2 * ∫ x in B5, gFun μ x * φ x| ≤
        (ω4 * (32 / 5) * (5 * (μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) + μ ^ 2 * (μ ^ 3 / 3 * Mφ))) * η ^ 4 := by
      intro η hη hη4
      let ψ : EN 5 → ℝ := fun x => originCut η x * φ x
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (originCut_contDiff hη).mul hφ.1
      have hψ_cs : HasCompactSupport ψ := hφ.2.1.mul_left
      have hψ_supp_sub : tsupport ψ ⊆ B5 ∩ {x : EN 5 | η ≤ ‖x‖} := by
        have hsub1 : tsupport ψ ⊆ tsupport φ ∩ {x : EN 5 | η ≤ ‖x‖} :=
          closure_minimal (fun x hx => ⟨subset_tsupport φ fun h0 => hx (by simp [ψ, h0]), by
            show η ≤ ‖x‖; by_contra hlt; push Not at hlt
            exact hx (by dsimp [ψ]; rw [originCut_eq_zero hη hlt.le, zero_mul])⟩)
            (isClosed_closure.inter (isClosed_le continuous_const continuous_norm))
        exact hsub1.trans fun x hx => ⟨hφ.2.2 hx.1, hx.2⟩
      have hψ_ne0 : ∀ x ∈ tsupport ψ, x ≠ 0 := fun x hx h0 => by
        have hle : η ≤ ‖x‖ := (hψ_supp_sub hx).2; rw [h0, norm_zero] at hle; linarith
      have hibp_j : ∀ j : Fin 5,
          ∫ x in B5, dgFun μ j x * pderiv j ψ x = - ∫ x in B5, pderiv j (dgFun μ j) x * ψ x := fun j => by
        have hibp := ibp_compact j hψ_cd hψ_cs
          (fun x hx => (dgFun_contDiffAt j (hψ_ne0 x hx)).continuousAt.continuousWithinAt)
          (fun x hx => (((dgFun_contDiffAt j (hψ_ne0 x hx)).fderiv_right (m := (0 : ℕ∞)) (by simp)).clm_apply
            contDiffAt_const).continuousAt.continuousWithinAt)
          (fun x hx => by
            have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
                (EuclideanSpace.single j 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
            have hfd0 : HasFDerivAt (dgFun μ j) (fderiv ℝ (dgFun μ j) x)
                (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
              simpa using ((dgFun_contDiffAt j (hψ_ne0 x hx)).differentiableAt (by simp)).hasFDerivAt
            exact hfd0.comp_hasDerivAt (0 : ℝ) hline)
        have h1 : ∫ x in B5, dgFun μ j x * pderiv j ψ x = ∫ x : EN 5, dgFun μ j x * pderiv j ψ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have h0 : pderiv j ψ x = 0 := by
              by_contra hne; exact hx (hψ_supp_sub (tsupport_pderiv_subset j (subset_tsupport _ hne))).1
            rw [h0, mul_zero]
        have h2 : ∫ x in B5, pderiv j (dgFun μ j) x * ψ x = ∫ x : EN 5, pderiv j (dgFun μ j) x * ψ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have h0 : ψ x = 0 := by by_contra hne; exact hx (hψ_supp_sub (subset_tsupport ψ hne)).1
            rw [h0, mul_zero]
        rw [h1, h2]; unfold pderiv at hibp ⊢; linarith
      have hψ_exact : ∑ j : Fin 5, (∫ x in B5, dgFun μ j x * pderiv j ψ x) =
          μ ^ 2 * ∫ x in B5, gFun μ x * ψ x := by
        simp_rw [hibp_j, Finset.sum_neg_distrib]
        have hi_j : ∀ j : Fin 5, IntegrableOn (fun x => pderiv j (dgFun μ j) x * ψ x) B5 volume := fun j => by
          have hcs : HasCompactSupport (fun x => pderiv j (dgFun μ j) x * ψ x) := hψ_cs.mul_left
          have hcont_all : Continuous (fun x => pderiv j (dgFun μ j) x * ψ x) := by
            rw [continuous_iff_continuousAt]; intro x
            by_cases hx : x ∈ tsupport ψ
            · exact (((dgFun_contDiffAt j (hψ_ne0 x hx)).fderiv_right (m := (0 : ℕ∞)) (by simp)).clm_apply
                contDiffAt_const).continuousAt.mul hψ_cd.continuous.continuousAt
            · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
                have h0 : ψ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
                simp [h0])
          exact (hcont_all.integrable_of_hasCompactSupport hcs).integrableOn
        rw [← integral_finsetSum _ fun j _ => hi_j j]
        have hsum_pt : ∀ x : EN 5, (∑ j : Fin 5, pderiv j (dgFun μ j) x * ψ x) = -μ ^ 2 * (gFun μ x * ψ x) := by
          intro x
          by_cases hx : x ∈ tsupport ψ
          · rw [← Finset.sum_mul, sum_pderiv_dgFun_eq μ (hψ_ne0 x hx)]; ring
          · have h0 : ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
            simp [h0]
        simp_rw [hsum_pt, integral_const_mul]; ring
      -- Subtract `hψ_exact` and bound on `Metric.ball 0 (2η)`!
      have hpderiv_ψ : ∀ (j : Fin 5) (x : EN 5), pderiv j ψ x =
          pderiv j (originCut η) x * φ x + originCut η x * pderiv j φ x := fun j x => by
        have hd : HasFDerivAt ψ _ x := ((originCut_contDiff hη).differentiable (by simp) x).hasFDerivAt.mul
          (hφ.1.differentiable (by simp) x).hasFDerivAt
        unfold pderiv; rw [hd.fderiv]; simp; ring
      have hball_sub : Metric.ball (0 : EN 5) (2 * η) ⊆ B5 := fun x hx => by
        simp only [B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
      have hvol_in : ∫ x in B5, (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x =
          ω4 * (32 / 5) * η ^ 5 := by
        rw [setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hball_sub]
        have hr := integral_ball_radial (R := 2 * η) (by linarith) (by linarith) (fun _ => (1 : ℝ))
        rw [hr, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * η)]
        simp only [mul_one, integral_pow]; norm_num; ring
      have hi_ind : IntegrableOn ((Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ))) B5 volume :=
        (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
      have hη1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
      have hMs := Mstep_pos
      have hdiff_j : ∀ j : Fin 5,
          |(∫ x in B5, dgFun μ j x * pderiv j φ x) - (∫ x in B5, dgFun μ j x * pderiv j ψ x)| ≤
          ((μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) / η) * (ω4 * (32 / 5) * η ^ 5) := fun j => by
        have hi1 : IntegrableOn (fun x => dgFun μ j x * pderiv j φ x) B5 volume :=
          integrableOn_mul_bdd ((dgFun_memLp hμ j).integrable one_le_two) (contDiff_pderiv hφ.1 j).continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hφ_le x).2 j)
        have hi2 : IntegrableOn (fun x => dgFun μ j x * pderiv j ψ x) B5 volume :=
          integrableOn_mul_bdd ((dgFun_memLp hμ j).integrable one_le_two) (contDiff_pderiv hψ_cd j).continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, hpderiv_ψ j x]
              exact (abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul]; exact mul_le_mul (pderiv_originCut_bound hη j x).2 (hφ_le x).1 (abs_nonneg _) (by positivity))
                (by rw [abs_mul, abs_of_nonneg (originCut_nonneg η x)]; exact mul_le_mul (originCut_le_one η x) ((hφ_le x).2 j) (abs_nonneg _) zero_le_one)))
        rw [← integral_sub hi1 hi2]
        calc |∫ x in B5, (dgFun μ j x * pderiv j φ x - dgFun μ j x * pderiv j ψ x)|
            ≤ ∫ x in B5, |dgFun μ j x * pderiv j φ x - dgFun μ j x * pderiv j ψ x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in B5, ((μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) / η) *
                (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x := by
              refine integral_mono_ae (hi1.sub hi2).abs (hi_ind.const_mul _)
                ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x hx => ?_))
              have hrewrite : dgFun μ j x * pderiv j φ x - dgFun μ j x * pderiv j ψ x =
                  (1 - originCut η x) * (dgFun μ j x * pderiv j φ x) -
                  dgFun μ j x * pderiv j (originCut η) x * φ x := by rw [hpderiv_ψ j x]; ring
              dsimp only; rw [hrewrite]
              by_cases h2 : ‖x‖ < 2 * η
              · have hm : x ∈ Metric.ball (0 : EN 5) (2 * η) := by simpa [Metric.mem_ball, dist_zero_right] using h2
                rw [Set.indicator_of_mem hm, mul_one]
                have h1m : |1 - originCut η x| ≤ 1 := by
                  rw [abs_of_nonneg (by linarith [originCut_le_one η x])]; linarith [originCut_nonneg η x]
                calc |(1 - originCut η x) * (dgFun μ j x * pderiv j φ x) - dgFun μ j x * pderiv j (originCut η) x * φ x|
                    ≤ |(1 - originCut η x) * (dgFun μ j x * pderiv j φ x)| +
                      |dgFun μ j x * pderiv j (originCut η) x * φ x| := abs_sub _ _
                  _ = |1 - originCut η x| * (|dgFun μ j x| * |pderiv j φ x|) +
                      |dgFun μ j x| * |pderiv j (originCut η) x| * |φ x| := by
                      rw [abs_mul, abs_mul, abs_mul, abs_mul]
                  _ ≤ 1 * (μ ^ 5 / 15 * Mφ) + (μ ^ 5 / 15) * (Mstep / η) * Mφ := add_le_add
                      (mul_le_mul h1m (mul_le_mul (abs_dgFun_le hμ j hx) ((hφ_le x).2 j) (abs_nonneg _) (by positivity))
                        (by positivity) zero_le_one)
                      (mul_le_mul (mul_le_mul (abs_dgFun_le hμ j hx) (pderiv_originCut_bound hη j x).2
                        (abs_nonneg _) (by positivity)) (hφ_le x).1 (abs_nonneg _) (by positivity))
                  _ ≤ (μ ^ 5 / 15 * Mφ) * (1 / η) + (μ ^ 5 / 15) * (Mstep / η) * Mφ := by
                      rw [one_mul]; exact add_le_add (le_mul_of_one_le_right (by positivity) hη1) le_rfl
                  _ = (μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) / η := by ring
              · push Not at h2
                have hnot : x ∉ Metric.ball (0 : EN 5) (2 * η) := by
                  simpa [Metric.mem_ball, dist_zero_right, not_lt] using h2
                rw [Set.indicator_of_notMem hnot, mul_zero, originCut_eq_one hη h2,
                  (pderiv_originCut_bound hη j x).1 (Or.inr h2)]
                simp
          _ = ((μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) / η) * (ω4 * (32 / 5) * η ^ 5) := by
              rw [integral_const_mul, hvol_in]
      have hdiff_g : |(∫ x in B5, gFun μ x * φ x) - (∫ x in B5, gFun μ x * ψ x)| ≤
          ((μ ^ 3 / 3 * Mφ) / η) * (ω4 * (32 / 5) * η ^ 5) := by
        have hi1 : IntegrableOn (fun x => gFun μ x * φ x) B5 volume :=
          integrableOn_mul_bdd ((gFun_memLp hμ).integrable one_le_two) hφ.1.continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hφ_le x).1)
        have hi2 : IntegrableOn (fun x => gFun μ x * ψ x) B5 volume :=
          integrableOn_mul_bdd ((gFun_memLp hμ).integrable one_le_two) hψ_cd.continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs]; dsimp [ψ]; rw [abs_mul, abs_of_nonneg (originCut_nonneg η x)]
              exact (mul_le_mul (originCut_le_one η x) (hφ_le x).1 (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
        rw [← integral_sub hi1 hi2]
        calc |∫ x in B5, (gFun μ x * φ x - gFun μ x * ψ x)|
            ≤ ∫ x in B5, |gFun μ x * φ x - gFun μ x * ψ x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in B5, ((μ ^ 3 / 3 * Mφ) / η) * (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x := by
              refine integral_mono_ae (hi1.sub hi2).abs (hi_ind.const_mul _)
                ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x _ => ?_))
              have hr : gFun μ x * φ x - gFun μ x * ψ x = (1 - originCut η x) * (gFun μ x * φ x) := by dsimp [ψ]; ring
              dsimp only; rw [hr]
              by_cases h2 : ‖x‖ < 2 * η
              · have hm : x ∈ Metric.ball (0 : EN 5) (2 * η) := by simpa [Metric.mem_ball, dist_zero_right] using h2
                rw [Set.indicator_of_mem hm, mul_one, abs_mul, abs_mul]
                have h1m : |1 - originCut η x| ≤ 1 := by
                  rw [abs_of_nonneg (by linarith [originCut_le_one η x])]; linarith [originCut_nonneg η x]
                calc |1 - originCut η x| * (|gFun μ x| * |φ x|)
                    ≤ 1 * (μ ^ 3 / 3 * Mφ) := mul_le_mul h1m
                        (mul_le_mul (abs_gFun_le hμ x) (hφ_le x).1 (abs_nonneg _) (by positivity))
                        (by positivity) zero_le_one
                  _ ≤ (μ ^ 3 / 3 * Mφ) * (1 / η) := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hη1
                  _ = (μ ^ 3 / 3 * Mφ) / η := by ring
              · push Not at h2
                have hnot : x ∉ Metric.ball (0 : EN 5) (2 * η) := by
                  simpa [Metric.mem_ball, dist_zero_right, not_lt] using h2
                rw [Set.indicator_of_notMem hnot, mul_zero, originCut_eq_one hη h2]; simp
          _ = ((μ ^ 3 / 3 * Mφ) / η) * (ω4 * (32 / 5) * η ^ 5) := by rw [integral_const_mul, hvol_in]
      have htri : (∑ j : Fin 5, ∫ x in B5, dgFun μ j x * pderiv j φ x) - μ ^ 2 * ∫ x in B5, gFun μ x * φ x =
          (∑ j : Fin 5, ((∫ x in B5, dgFun μ j x * pderiv j φ x) - (∫ x in B5, dgFun μ j x * pderiv j ψ x))) -
          μ ^ 2 * ((∫ x in B5, gFun μ x * φ x) - (∫ x in B5, gFun μ x * ψ x)) := by
        rw [Finset.sum_sub_distrib, hψ_exact]; ring
      rw [htri]
      calc |(∑ j : Fin 5, ((∫ x in B5, dgFun μ j x * pderiv j φ x) - (∫ x in B5, dgFun μ j x * pderiv j ψ x))) -
              μ ^ 2 * ((∫ x in B5, gFun μ x * φ x) - (∫ x in B5, gFun μ x * ψ x))|
          ≤ (∑ j : Fin 5, |(∫ x in B5, dgFun μ j x * pderiv j φ x) - (∫ x in B5, dgFun μ j x * pderiv j ψ x)|) +
            μ ^ 2 * |(∫ x in B5, gFun μ x * φ x) - (∫ x in B5, gFun μ x * ψ x)| := by
            calc _ ≤ |∑ j : Fin 5, _| + |μ ^ 2 * _| := abs_sub _ _
              _ ≤ _ := add_le_add (Finset.abs_sum_le_sum_abs _ _) (by rw [abs_mul, abs_of_nonneg (sq_nonneg μ)])
        _ ≤ (∑ _j : Fin 5, ((μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) / η) * (ω4 * (32 / 5) * η ^ 5)) +
            μ ^ 2 * (((μ ^ 3 / 3 * Mφ) / η) * (ω4 * (32 / 5) * η ^ 5)) :=
            add_le_add (Finset.sum_le_sum fun j _ => hdiff_j j) (mul_le_mul_of_nonneg_left hdiff_g (sq_nonneg μ))
        _ = (ω4 * (32 / 5) * (5 * (μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) + μ ^ 2 * (μ ^ 3 / 3 * Mφ))) * η ^ 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hη.ne']; ring
    have habs0 : |(∑ j : Fin 5, ∫ x in B5, dgFun μ j x * pderiv j φ x) - μ ^ 2 * ∫ x in B5, gFun μ x * φ x| = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
      rw [zero_add]
      let K : ℝ := ω4 * (32 / 5) * (5 * (μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) + μ ^ 2 * (μ ^ 3 / 3 * Mφ)) + 1
      have hK : 0 < K := by dsimp [K]; have := ω4_pos; have := Mstep_pos; positivity
      let η : ℝ := min (1 / 8) (min 1 (ε / K))
      have hη_pos : 0 < η := lt_min (by norm_num) (lt_min zero_lt_one (div_pos hε hK))
      have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hηε : η ≤ ε / K := (min_le_right _ _).trans (min_le_right _ _)
      have hpow4 : η ^ 4 ≤ η := by
        have hsq : η ^ 2 ≤ η := by nlinarith
        nlinarith [sq_nonneg η]
      have hK1 : K - 1 = ω4 * (32 / 5) * (5 * (μ ^ 5 / 15 * Mφ + μ ^ 5 / 15 * Mφ * Mstep) + μ ^ 2 * (μ ^ 3 / 3 * Mφ)) := by
        dsimp [K]; ring
      have hK1_nn : 0 ≤ K - 1 := by rw [hK1]; have := ω4_pos; have := Mstep_pos; positivity
      calc _ ≤ (K - 1) * η ^ 4 := by rw [hK1]; exact hsmall η hη_pos hη4
        _ ≤ K * η := by nlinarith [pow_nonneg hη_pos.le 4]
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hηε hK.le
        _ = ε := mul_div_cancel₀ ε hK.ne'
    linarith [abs_eq_zero.mp habs0]
  -- Step 2: pass from test functions to arbitrary `v ∈ InH01 B5`!
  obtain ⟨gv, hgv, hav⟩ := hv
  have hgv_eq : gv = weakGrad B5 v := (weakGrad_eq_of_hasWeakGradOn hgv).symm
  have habs0 : |dirichletInner B5 (gL2 k) v - μ ^ 2 * @inner ℝ L2B _ (gL2 k) v| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    rw [zero_add]
    let C : ℝ := (∑ j : Fin 5, ‖dgL2 k j‖) + μ ^ 2 * ‖gL2 k‖ + 1
    have hC : 0 < C := by
      have hnn : 0 ≤ ∑ j : Fin 5, ‖dgL2 k j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have : 0 ≤ μ ^ 2 * ‖gL2 k‖ := by positivity
      linarith
    obtain ⟨φ, hφ, hε'⟩ := hav (ε / C) (div_pos hε hC)
    obtain ⟨φL, gφL, hφ_ae, hgφ_ae, _, _⟩ := testFun_mem_inH01 hφ
    have hφ_eq : ∑ j : Fin 5, @inner ℝ L2B _ (dgL2 k j) (gφL j) = μ ^ 2 * @inner ℝ L2B _ (gL2 k) φL := by
      have h1 : ∀ j : Fin 5, @inner ℝ L2B _ (dgL2 k j) (gφL j) = ∫ x in B5, dgFun μ j x * pderiv j φ x := fun j => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [dgL2_coeFn k j, hgφ_ae j] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
      have h2 : @inner ℝ L2B _ (gL2 k) φL = ∫ x in B5, gFun μ x * φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [gL2_coeFn k, hφ_ae] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
      simp_rw [h1, h2]; exact htest φ hφ
    have hv_lt : ‖v - φL‖ < ε / C := by
      have hsq : ‖v - φL‖ ^ 2 ≤ (∫ x in B5, ((v : EN 5 → ℝ) x - φ x) ^ 2) +
          ∑ i : Fin 5, (∫ x in B5, ((gv i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) := by
        have hL : ‖v - φL‖ ^ 2 = ∫ x in B5, ((v : EN 5 → ℝ) x - φ x) ^ 2 := by
          rw [l2_norm_sq_eq_integral]
          exact integral_congr_ae ((Lp.coeFn_sub v φL).mp (hφ_ae.mono fun x hφx hs => by
            dsimp only; rw [hs, Pi.sub_apply, hφx]))
        rw [hL]
        have hnn : 0 ≤ ∑ i : Fin 5, ∫ x in B5, ((gv i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => integral_nonneg (μ := μB) fun _ => sq_nonneg _
        linarith
      nlinarith [norm_nonneg (v - φL), div_pos hε hC]
    have hgv_lt : ∀ j : Fin 5, ‖weakGrad B5 v j - gφL j‖ < ε / C := fun j => by
      have hsq : ‖weakGrad B5 v j - gφL j‖ ^ 2 ≤ (∫ x in B5, ((v : EN 5 → ℝ) x - φ x) ^ 2) +
          ∑ i : Fin 5, (∫ x in B5, ((gv i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) := by
        have hL : ‖weakGrad B5 v j - gφL j‖ ^ 2 =
            ∫ x in B5, ((gv j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 := by
          rw [← hgv_eq, l2_norm_sq_eq_integral]
          exact integral_congr_ae ((Lp.coeFn_sub (gv j) (gφL j)).mp ((hgφ_ae j).mono fun x hgx hs => by
            dsimp only; rw [hs, Pi.sub_apply, hgx]; rfl))
        rw [hL]
        have hsingle := Finset.single_le_sum (f := fun i : Fin 5 => ∫ x in B5, ((gv i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
          (fun _ _ => integral_nonneg (μ := μB) fun _ => sq_nonneg _) (Finset.mem_univ j)
        have hnn : 0 ≤ ∫ x in B5, ((v : EN 5 → ℝ) x - φ x) ^ 2 := integral_nonneg (μ := μB) fun _ => sq_nonneg _
        linarith
      nlinarith [norm_nonneg (weakGrad B5 v j - gφL j), div_pos hε hC]
    have hdiff : dirichletInner B5 (gL2 k) v - μ ^ 2 * @inner ℝ L2B _ (gL2 k) v =
        (∑ j : Fin 5, @inner ℝ L2B _ (dgL2 k j) (weakGrad B5 v j - gφL j)) -
        μ ^ 2 * @inner ℝ L2B _ (gL2 k) (v - φL) := by
      unfold dirichletInner; rw [weakGrad_gL2 k]
      simp_rw [inner_sub_right, Finset.sum_sub_distrib]
      linear_combination hφ_eq
    rw [hdiff]
    calc |(∑ j : Fin 5, @inner ℝ L2B _ (dgL2 k j) (weakGrad B5 v j - gφL j)) -
            μ ^ 2 * @inner ℝ L2B _ (gL2 k) (v - φL)|
        ≤ (∑ j : Fin 5, |@inner ℝ L2B _ (dgL2 k j) (weakGrad B5 v j - gφL j)|) +
          μ ^ 2 * |@inner ℝ L2B _ (gL2 k) (v - φL)| := by
          calc _ ≤ |∑ j : Fin 5, _| + |μ ^ 2 * _| := abs_sub _ _
            _ ≤ _ := add_le_add (Finset.abs_sum_le_sum_abs _ _) (by rw [abs_mul, abs_of_nonneg (sq_nonneg μ)])
      _ ≤ (∑ j : Fin 5, ‖dgL2 k j‖ * (ε / C)) + μ ^ 2 * (‖gL2 k‖ * (ε / C)) :=
          add_le_add
            (Finset.sum_le_sum fun j _ => (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hgv_lt j).le (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg _))) (sq_nonneg μ))
      _ = ((∑ j : Fin 5, ‖dgL2 k j‖) + μ ^ 2 * ‖gL2 k‖) * (ε / C) := by rw [← Finset.sum_mul]; ring
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (div_pos hε hC).le
      _ = ε := mul_div_cancel₀ ε hC.ne'
  linarith [abs_eq_zero.mp habs0]

/-- `gL2 k` has strictly positive `L²` norm (via `gRad μ r ≥ μ³/6` on `(0, 1/μ)`). -/
lemma gL2_norm_pos (k : ℕ) : 0 < ‖gL2 k‖ := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hμ_gt1 : 1 < μ := muRoot_gt_one k
  have hinv_lt1 : 1 / μ < 1 := (div_lt_one hμ).mpr hμ_gt1
  have hsq_pos : 0 < ‖gL2 k‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hcongr_g : ∫ x in B5, ((gL2 k : EN 5 → ℝ) x) ^ 2 = ∫ x in B5, (gFun μ x) ^ 2 :=
      integral_congr_ae ((gL2_coeFn k).mono fun x hx => by dsimp only; rw [hx])
    change 0 < ∫ x in B5, ((gL2 k : EN 5 → ℝ) x) ^ 2
    rw [hcongr_g]
    have hge : ∫ x in Metric.ball (0 : EN 5) (1 / μ), (μ ^ 3 / 6) ^ 2 ≤ ∫ x in B5, (gFun μ x) ^ 2 := by
      have hsub : Metric.ball (0 : EN 5) (1 / μ) ⊆ B5 := fun x hx => by
        simp only [B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
      calc ∫ x in Metric.ball (0 : EN 5) (1 / μ), (μ ^ 3 / 6) ^ 2
          ≤ ∫ x in Metric.ball (0 : EN 5) (1 / μ), (gFun μ x) ^ 2 := by
            refine integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
              (((gFun_memLp hμ).integrable_sq).mono_measure (Measure.restrict_mono hsub le_rfl))
              ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun x hx => ?_))
            dsimp only
            have hxr : ‖x‖ < 1 / μ := by simpa [Metric.mem_ball, dist_zero_right] using hx
            by_cases hx0 : x = 0
            · subst hx0; unfold gFun; rw [if_pos rfl]; nlinarith [pow_pos hμ 3]
            · unfold gFun; rw [if_neg hx0]
              have hnr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              have hs1 : μ * ‖x‖ ≤ 1 := by
                have := mul_le_mul_of_nonneg_left hxr.le hμ.le
                rwa [mul_one_div_cancel hμ.ne'] at this
              have hlb : μ ^ 3 / 6 ≤ gRad μ ‖x‖ := by
                unfold gRad; rw [le_div_iff₀ (pow_pos hnr 3)]
                have h := sin_sub_mul_cos_ge_of_le_one (mul_nonneg hμ.le hnr.le) hs1
                linarith [show (μ * ‖x‖) ^ 3 / 6 = μ ^ 3 / 6 * ‖x‖ ^ 3 by ring]
              nlinarith [pow_pos hμ 3]
        _ ≤ ∫ x in B5, (gFun μ x) ^ 2 :=
            setIntegral_mono_set ((gFun_memLp hμ).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
    have hball_pos : 0 < ∫ x in Metric.ball (0 : EN 5) (1 / μ), (μ ^ 3 / 6) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EN 5) (by positivity)).ne'
        measure_ball_lt_top.ne) (sq_pos_of_pos (by positivity))
    linarith
  nlinarith [norm_nonneg (gL2 k)]

/-- `L²`-normalized explicit 5D radial Dirichlet eigenfunctions `ψRad k` (`k : ℕ`). -/
noncomputable def ψRad (k : ℕ) : L2B := ‖gL2 k‖⁻¹ • gL2 k

lemma ψRad_norm (k : ℕ) : ‖ψRad k‖ = 1 := by
  unfold ψRad
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (gL2_norm_pos k).ne']

lemma ψRad_mem_inH01 (k : ℕ) : InH01 B5 (ψRad k) :=
  inH01_smul _ (gL2_mem_inH01 k)

lemma ψRad_eigen_eq (k : ℕ) (v : L2B) (hv : InH01 B5 v) :
    dirichletInner B5 (ψRad k) v = (muRoot k) ^ 2 * @inner ℝ L2B _ (ψRad k) v := by
  unfold ψRad dirichletInner
  rw [weakGrad_smul _ (gL2_mem_inH01 k)]
  simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  have h := gL2_eigen_eq k v hv
  unfold dirichletInner at h
  rw [h]; ring

/-- `ψRad k` is an eigenvector of `resolventR` with eigenvalue `αRad k = (1 + (muRoot k)² )⁻¹`. -/
noncomputable def αRad (k : ℕ) : ℝ := (1 + (muRoot k) ^ 2)⁻¹

lemma αRad_pos (k : ℕ) : 0 < αRad k := by unfold αRad; positivity

lemma αRad_lt_one (k : ℕ) : αRad k < 1 := by
  unfold αRad; rw [inv_lt_one_iff₀]; right; linarith [sq_pos_of_pos (muRoot_pos k)]

lemma αRad_strictAnti : StrictAnti αRad := fun a b h => by
  unfold αRad
  exact inv_strictAnti₀ (by positivity) (by nlinarith [muRoot_strictMono h, muRoot_pos a])

lemma αRad_tendsto_zero : Tendsto αRad atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => 1 + (muRoot k) ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero |>.comp muRoot_tendsto)
  exact tendsto_inv_atTop_zero.comp h1

lemma resolventR_ψRad (k : ℕ) : resolventR (ψRad k) = αRad k • ψRad k := by
  have hH : resolventH01 (ψRad k) = αRad k • H01B.mk (ψRad k) (ψRad_mem_inH01 k) := by
    apply ext_inner_right ℝ; intro φ
    rw [resolventH01_spec, real_inner_smul_left (F := H01B), H01B.inner_eq, H01B.mk_val,
      ψRad_eigen_eq k φ.val φ.mem]
    have hne : (1 + (muRoot k) ^ 2) ≠ 0 := by positivity
    unfold αRad; field_simp [hne]
  exact congrArg H01B.val hH

lemma ψRad_orthonormal : Orthonormal ℝ ψRad := by
  rw [orthonormal_iff_ite]
  intro m n
  by_cases hmn : m = n
  · subst hmn; rw [if_pos rfl, real_inner_self_eq_norm_sq, ψRad_norm, one_pow]
  · rw [if_neg hmn]
    have h1 := resolventR_selfAdjoint (ψRad m) (ψRad n)
    rw [resolventR_ψRad m, resolventR_ψRad n, real_inner_smul_left, real_inner_smul_right] at h1
    have hne : αRad m ≠ αRad n := αRad_strictAnti.injective.ne hmn
    exact (mul_eq_zero.mp (by linarith : (αRad m - αRad n) * @inner ℝ L2B _ (ψRad m) (ψRad n) = 0)).resolve_left
      (sub_ne_zero.mpr hne)

/-! ### Weak Gradient = 0 ⇒ Locally Constant & Simplicity of `λ₀ = -(muRoot 0)²` -/

/-- A 1D smooth compactly supported bump on `(a, b)` with integral `1`. -/
private lemma exists_test1D_integral_one {a b : ℝ} (hab : a < b) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Set.Ioo a b ∧ ∫ t : ℝ, η t = 1 := by
  let c : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  let b0 : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hcs : HasCompactSupport (b0 : ℝ → ℝ) := b0.hasCompactSupport
  have hsupp : tsupport (b0 : ℝ → ℝ) ⊆ Set.Ioo a b :=
    b0.tsupport_eq.symm ▸ fun t ht => by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      exact ⟨by dsimp [b0, c, r] at ht; linarith, by dsimp [b0, c, r] at ht; linarith⟩
  have hint_pos : 0 < ∫ t : ℝ, (b0 : ℝ → ℝ) t := by
    have h1 : ∫ t in Set.Ioo (c - r) (c + r), (1 : ℝ) ≤ ∫ t : ℝ, (b0 : ℝ → ℝ) t := by
      calc ∫ t in Set.Ioo (c - r) (c + r), (1 : ℝ)
          ≤ ∫ t in Set.Ioo (c - r) (c + r), (b0 : ℝ → ℝ) t := by
            refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioo]))
              (b0.continuous.integrable_of_hasCompactSupport hcs).integrableOn measurableSet_Ioo fun t ht => ?_
            have h1b : (b0 : ℝ → ℝ) t = 1 := b0.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            linarith
        _ ≤ ∫ t : ℝ, (b0 : ℝ → ℝ) t :=
            setIntegral_le_integral (b0.continuous.integrable_of_hasCompactSupport hcs) (ae_of_all _ fun _ => b0.nonneg)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, mul_one] at h1
    linarith
  let I : ℝ := ∫ t : ℝ, (b0 : ℝ → ℝ) t
  refine ⟨fun t => I⁻¹ * b0 t, contDiff_const.mul b0.contDiff, hcs.mul_left,
    (closure_minimal (t := tsupport (b0 : ℝ → ℝ)) (fun t ht => subset_tsupport _ fun h0 =>
      (Function.mem_support.mp ht) (by simp [h0])) isClosed_closure).trans hsupp, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hint_pos.ne']

/-- If `w ∈ L¹(boxEN A B)` has zero weak gradient on `boxEN A B`, then `w` is a.e. constant on `boxEN A B`. -/
private lemma ae_const_of_weakGrad_zero_box (A B : Fin 5 → ℝ) (hAB : ∀ j, A j < B j)
    {w : EN 5 → ℝ} (hw : IntegrableOn w (boxEN A B) volume)
    (hgrad0 : ∀ (j : Fin 5) (φ : EN 5 → ℝ), IsTestFunOn (boxEN A B) φ →
      ∫ x in boxEN A B, w x * pderiv j φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (boxEN A B)), w x = c := by
  have hex_η : ∀ j : Fin 5, ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Set.Ioo (A j) (B j) ∧ ∫ t : ℝ, η t = 1 :=
    fun j => exists_test1D_integral_one (hAB j)
  choose η hη_cd hη_cs hη_supp hη_int using hex_η
  let c : ℝ := ∫ x in boxEN A B, w x * ∏ j : Fin 5, η j (x j)
  refine ⟨c, ?_⟩
  have hdiff_int : IntegrableOn (fun x => w x - c) (boxEN A B) volume := by
    have hvol_lt : volume (boxEN A B) < ⊤ := by
      have hpre := boxEN_preimage A B
      rw [← hpre, mp_toPi5.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
      change (Measure.pi fun _ : Fin 5 => (volume : Measure ℝ)) _ < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun j _ => by simp [Real.volume_Ioo]
    exact hw.sub (integrableOn_const (hs := hvol_lt.ne))
  have hae0 : ∀ᵐ x ∂(volume.restrict (boxEN A B)), w x - c = 0 := by
    refine ae_eq_zero_of_forall_prodTest_boxEN A B hdiff_int fun ψ hψ => ?_
    let I : Fin 5 → ℝ := fun j => ∫ t : ℝ, ψ j t
    -- 1D antiderivative `Φ m s = ∫ t in (A m)..s, (ψ m t - I m * η m t)` supported in `(A m, B m)`!
    let h1d : Fin 5 → ℝ → ℝ := fun m t => ψ m t - I m * η m t
    let Φ : Fin 5 → ℝ → ℝ := fun m s => ∫ t in (A m)..s, h1d m t
    have hh_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (h1d m) := fun m => (hψ m).1.sub (contDiff_const.mul (hη_cd m))
    have hh_cs : ∀ m, HasCompactSupport (h1d m) := fun m => (hψ m).2.1.sub (hη_cs m).mul_left
    have hh_supp : ∀ m, tsupport (h1d m) ⊆ Set.Ioo (A m) (B m) := fun m =>
      (tsupport_sub (f := ψ m) (g := fun t => I m * η m t)).trans
        (Set.union_subset (hψ m).2.2 ((closure_minimal (t := tsupport (η m)) (fun t ht => subset_tsupport _ fun h0 =>
          (Function.mem_support.mp ht) (by simp [h0])) isClosed_closure).trans (hη_supp m)))
    have hh_int0 : ∀ m, ∫ t : ℝ, h1d m t = 0 := fun m => by
      dsimp [h1d]
      rw [integral_sub ((hψ m).1.continuous.integrable_of_hasCompactSupport (hψ m).2.1)
        (((hη_cd m).continuous.integrable_of_hasCompactSupport (hη_cs m)).const_mul (I m)),
        integral_const_mul, hη_int m, mul_one, sub_self]
    have hΦ_deriv : ∀ m s, HasDerivAt (Φ m) (h1d m s) s := fun m s =>
      intervalIntegral.integral_hasDerivAt_right ((hh_cd m).continuous.intervalIntegrable _ _)
        ((hh_cd m).continuous.stronglyMeasurableAtFilter _ _) (hh_cd m).continuous.continuousAt
    have hΦ_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (Φ m) := fun m =>
      contDiff_infty_iff_deriv.mpr ⟨fun s => (hΦ_deriv m s).differentiableAt, by
        rw [show deriv (Φ m) = h1d m from funext fun s => (hΦ_deriv m s).deriv]
        exact hh_cd m⟩
    have hΦ_supp_ab : ∀ m, ∃ a' b', A m < a' ∧ a' < b' ∧ b' < B m ∧ ∀ s, s ∉ Set.Ioo a' b' → Φ m s = 0 := by
      intro m
      have hK_comp : IsCompact (tsupport (h1d m)) := hh_cs m
      by_cases hne : (tsupport (h1d m)).Nonempty
      · obtain ⟨t_min, ht_min, hle_min⟩ := hK_comp.exists_isMinOn hne continuousOn_id
        obtain ⟨t_max, ht_max, hge_max⟩ := hK_comp.exists_isMaxOn hne continuousOn_id
        have hAmin : A m < t_min := (hh_supp m ht_min).1
        have hmaxB : t_max < B m := (hh_supp m ht_max).2
        have ht_le : t_min ≤ t_max := hle_min ht_max
        let a' : ℝ := (A m + t_min) / 2
        let b' : ℝ := (t_max + B m) / 2
        have hlt_a : A m < a' ∧ a' < t_min := ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
        have hlt_b : t_max < b' ∧ b' < B m := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
        refine ⟨a', b', hlt_a.1, by linarith, hlt_b.2, fun s hs => ?_⟩
        have hnot_out : ∀ t, t < t_min ∨ t_max < t → h1d m t = 0 := fun t ht => by
          by_contra h0
          have hm := subset_tsupport (h1d m) h0
          rcases ht with h1 | h2
          · have : t_min ≤ t := hle_min hm; linarith
          · have : t ≤ t_max := hge_max hm; linarith
        simp only [Set.mem_Ioo, not_and, not_lt] at hs
        by_cases hs1 : s ≤ a'
        · dsimp [Φ]
          refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
          rw [Set.mem_uIcc] at ht
          rcases ht with ⟨_, hts⟩ | ⟨hts, _⟩
          · exact hnot_out t (Or.inl (by linarith))
          · exact hnot_out t (Or.inl (by linarith))
        · have hs2 : b' ≤ s := hs (not_le.mp hs1)
          have hint_eq : Φ m s = ∫ t : ℝ, h1d m t := by
            dsimp [Φ]
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
              simp only [Set.mem_Ioc, not_and, not_le] at ht
              by_cases h1 : t ≤ A m
              · exact hnot_out t (Or.inl (by linarith))
              · exact hnot_out t (Or.inr (by linarith [ht (not_le.mp h1)]))
          rw [hint_eq, hh_int0 m]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have h0_all : ∀ t, h1d m t = 0 := fun t => by
          by_contra h; have := subset_tsupport (h1d m) h; rw [hne] at this; exact this
        let a' : ℝ := A m + (B m - A m) / 3
        let b' : ℝ := B m - (B m - A m) / 3
        refine ⟨a', b', by dsimp [a']; linarith [hAB m], by dsimp [a', b']; linarith [hAB m],
          by dsimp [b']; linarith [hAB m], fun s _ => ?_⟩
        dsimp [Φ]; simp [h0_all]
    have hΦ_cs_supp : ∀ m, HasCompactSupport (Φ m) ∧ tsupport (Φ m) ⊆ Set.Ioo (A m) (B m) := fun m => by
      obtain ⟨a', b', ha', hab', hb', hzero⟩ := hΦ_supp_ab m
      have hsub : Function.support (Φ m) ⊆ Set.Icc a' b' := fun s hs => by
        by_contra hnot; exact (Function.mem_support.mp hs) (hzero s fun h => hnot ⟨h.1.le, h.2.le⟩)
      exact ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
        (closure_minimal hsub isClosed_Icc).trans fun s hs => ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩⟩
    -- Build telescoping 5D test functions `φ_m`!
    let factor : Fin 5 → Fin 5 → ℝ → ℝ := fun m j t =>
      if j < m then I j * η j t else if j = m then Φ m t else ψ j t
    let φ : Fin 5 → EN 5 → ℝ := fun m x => ∏ j : Fin 5, factor m j (x j)
    have hφ_test : ∀ m : Fin 5, IsTestFunOn (boxEN A B) (φ m) := fun m => by
      have hfac_props : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (factor m j) ∧
          HasCompactSupport (factor m j) ∧ tsupport (factor m j) ⊆ Set.Ioo (A j) (B j) := fun j => by
        dsimp [factor]; split_ifs with h1 h2
        · exact ⟨contDiff_const.mul (hη_cd j), (hη_cs j).mul_left,
            (closure_minimal (t := tsupport (η j)) (fun t ht => subset_tsupport _ fun h0 =>
              (Function.mem_support.mp ht) (by simp [h0])) isClosed_closure).trans (hη_supp j)⟩
        · subst h2; exact ⟨hΦ_cd j, (hΦ_cs_supp j).1, (hΦ_cs_supp j).2⟩
        · exact hψ j
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (φ m) :=
        contDiff_finset_prod' Finset.univ (fun j (x : EN 5) => factor m j (x j)) fun j _ =>
          (hfac_props j).1.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
      let Kpi : Set (EN 5) := toPi5 ⁻¹' Set.univ.pi (fun j : Fin 5 => tsupport (factor m j))
      have hK_sub : Function.support (φ m) ⊆ Kpi := fun x hx j _ =>
        subset_tsupport (factor m j) fun h0 => (Function.mem_support.mp hx) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hK_closed : IsClosed Kpi :=
        (isClosed_set_pi fun j _ => isClosed_closure).preimage (EuclideanSpace.equiv (Fin 5) ℝ).continuous
      have hK_comp : IsCompact Kpi := by
        have h1 := (isCompact_univ_pi fun j => (hfac_props j).2.1).image (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous
        convert h1 using 1; ext x
        simp only [Kpi, toPi5, Set.mem_preimage, Set.mem_univ_pi, Set.mem_image]
        exact ⟨fun h => ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ i => hyx ▸ hy i⟩
      exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_comp hK_sub,
        (closure_minimal hK_sub hK_closed).trans fun x hx j => (hfac_props j).2.2 (hx j trivial)⟩
    have hpd_φ : ∀ (m : Fin 5) (x : EN 5), pderiv m (φ m) x =
        (∏ j ∈ Finset.univ.erase m, factor m j (x j)) * h1d m (x m) := fun m x => by
      have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single m (1 : ℝ))
          (EuclideanSpace.single m 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single m (1 : ℝ))).const_add x
      have hfd0 : HasFDerivAt (φ m) (fderiv ℝ (φ m) x) (x + (0 : ℝ) • EuclideanSpace.single m (1 : ℝ)) := by
        simpa using ((hφ_test m).1.differentiable (by simp) x).hasFDerivAt
      have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
      have hconst_prod : ∀ s : ℝ, φ m (x + s • EuclideanSpace.single m (1 : ℝ)) =
          (∏ j ∈ Finset.univ.erase m, factor m j (x j)) * Φ m (x m + s) := fun s => by
        dsimp [φ]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ m := Finset.ne_of_mem_erase hj
          simp [hne]
        · have hfm : factor m m = Φ m := by ext t; simp [factor]
          rw [hfm]; simp
      have h2 : HasDerivAt (fun s : ℝ => φ m (x + s • EuclideanSpace.single m (1 : ℝ)))
          ((∏ j ∈ Finset.univ.erase m, factor m j (x j)) * h1d m (x m)) 0 := by
        rw [show (fun s : ℝ => φ m (x + s • EuclideanSpace.single m (1 : ℝ))) =
          fun s => (∏ j ∈ Finset.univ.erase m, factor m j (x j)) * Φ m (x m + s) from funext hconst_prod]
        have hshift : HasDerivAt (fun s : ℝ => Φ m (x m + s)) (h1d m (x m)) 0 := by
          have ha : HasDerivAt (fun s : ℝ => x m + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x m)
          exact ((hΦ_deriv m (x m + 0)).comp (0 : ℝ) ha).congr_deriv (by simp)
        exact hshift.const_mul _
      exact h1.unique h2
    -- Telescoping sum identity for `∏ ψ - ∏ (I * η)`!
    have htele : ∀ x : EN 5, (∏ j : Fin 5, ψ j (x j)) - (∏ j : Fin 5, I j * η j (x j)) =
        ∑ m : Fin 5, pderiv m (φ m) x := by
      intro x
      simp_rw [hpd_φ]
      let P : ℕ → ℝ := fun k => ∏ j : Fin 5, if (j : ℕ) < k then I j * η j (x j) else ψ j (x j)
      have hP0 : P 0 = ∏ j : Fin 5, ψ j (x j) := by simp [P]
      have hP5 : P 5 = ∏ j : Fin 5, I j * η j (x j) := by
        dsimp [P]; refine Finset.prod_congr rfl fun j _ => by rw [if_pos j.isLt]
      have hstep : ∀ k : Fin 5, P k - P (k + 1) =
          (∏ j ∈ Finset.univ.erase k, factor k j (x j)) * h1d k (x k) := fun k => by
        have hPk : P k = (∏ j ∈ Finset.univ.erase k, factor k j (x j)) * ψ k (x k) := by
          dsimp [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ k := Finset.ne_of_mem_erase hj
            dsimp [factor]; rw [if_neg hne]; simp only [Fin.lt_def]
          · rw [if_neg (lt_irrefl _)]
        have hPk1 : P (k + 1) = (∏ j ∈ Finset.univ.erase k, factor k j (x j)) * (I k * η k (x k)) := by
          dsimp [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ k := Finset.ne_of_mem_erase hj
            have hiff : (j : ℕ) < (k : ℕ) + 1 ↔ j < k := by
              rw [Fin.lt_def]; constructor <;> intro h <;> have : (j : ℕ) ≠ (k : ℕ) := fun e => hne (Fin.ext e) <;> omega
            dsimp [factor]; rw [if_neg hne, if_congr hiff rfl rfl]
          · rw [if_pos (Nat.lt_succ_self _)]
        rw [hPk, hPk1]; dsimp [h1d]; ring
      have hsum_tele : ∑ m : Fin 5, (P m - P (m + 1)) = P 0 - P 5 := by
        simp [Fin.sum_univ_five]; ring
      rw [← hP0, ← hP5, ← hsum_tele]
      exact Finset.sum_congr rfl fun m _ => hstep m
    -- Integrate against `w` and use `hgrad0`!
    have hi_wprod : ∀ (F : EN 5 → ℝ), Continuous F → HasCompactSupport F → IntegrableOn (fun x => w x * F x) (boxEN A B) volume :=
      fun F hFc hFcs => by
        obtain ⟨M, hM⟩ := hFcs.exists_bound_of_continuousOn hFc.continuousOn
        exact integrableOn_mul_bdd (C := max M 0) hw hFc.aestronglyMeasurable (ae_of_all _ fun x => by
          by_cases hx : x ∈ tsupport F
          · exact (hM x hx).trans (le_max_left M 0)
          · have h0 : F x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
            rw [h0, norm_zero]; exact le_max_right M 0)
    have hprod_cs : ∀ (f : Fin 5 → ℝ → ℝ), (∀ j, HasCompactSupport (f j)) →
        HasCompactSupport (fun x : EN 5 => ∏ j : Fin 5, f j (x j)) := fun f hf => by
      let Kpi : Set (EN 5) := toPi5 ⁻¹' Set.univ.pi (fun j : Fin 5 => tsupport (f j))
      have hcomp : IsCompact Kpi := by
        have h1 := (isCompact_univ_pi fun j => hf j).image (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous
        convert h1 using 1; ext x
        simp only [Kpi, toPi5, Set.mem_preimage, Set.mem_univ_pi, Set.mem_image]
        exact ⟨fun h => ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hyx⟩ i => hyx ▸ hy i⟩
      exact HasCompactSupport.of_support_subset_isCompact hcomp fun x hx j _ =>
        subset_tsupport (f j) fun h0 => (Function.mem_support.mp hx) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hw_eq : ∫ x in boxEN A B, w x * (∏ j : Fin 5, ψ j (x j)) = c * ∏ j : Fin 5, I j := by
      have hi1 := hi_wprod (fun x => ∏ j : Fin 5, ψ j (x j))
        (continuous_finsetProd _ fun j _ => (hψ j).1.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
        (hprod_cs ψ fun j => (hψ j).2.1)
      have hi2 := hi_wprod (fun x => ∏ j : Fin 5, I j * η j (x j))
        (continuous_finsetProd _ fun j _ => (continuous_const.mul (hη_cd j).continuous).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
        (hprod_cs (fun j t => I j * η j t) fun j => (hη_cs j).mul_left)
      have hsub_int : (∫ x in boxEN A B, w x * (∏ j : Fin 5, ψ j (x j))) -
          (∫ x in boxEN A B, w x * (∏ j : Fin 5, I j * η j (x j))) = 0 := by
        rw [← integral_sub hi1 hi2]
        have hrew : (fun x : EN 5 => w x * (∏ j : Fin 5, ψ j (x j)) - w x * (∏ j : Fin 5, I j * η j (x j))) =
            fun x => ∑ m : Fin 5, w x * pderiv m (φ m) x := by
          ext x; rw [← mul_sub, htele x, Finset.mul_sum]
        rw [hrew, integral_finsetSum _ fun m _ =>
          hi_wprod (pderiv m (φ m)) (contDiff_pderiv (hφ_test m).1 m).continuous
            (hasCompactSupport_pderiv (hφ_test m).2.1 m)]
        exact Finset.sum_eq_zero fun m _ => hgrad0 m (φ m) (hφ_test m)
      have h2_eq : ∫ x in boxEN A B, w x * (∏ j : Fin 5, I j * η j (x j)) = c * ∏ j : Fin 5, I j := by
        have hpt : (fun x : EN 5 => w x * (∏ j : Fin 5, I j * η j (x j))) =
            fun x => (∏ j : Fin 5, I j) * (w x * ∏ j : Fin 5, η j (x j)) := by
          ext x; rw [Finset.prod_mul_distrib]; ring
        rw [hpt, integral_const_mul]; dsimp [c]; ring
      linarith
    have hc_eq : ∫ x in boxEN A B, c * (∏ j : Fin 5, ψ j (x j)) = c * ∏ j : Fin 5, I j := by
      rw [integral_const_mul]
      congr 1
      have hpull := mp_toPi5.setIntegral_preimage_emb toPi5.measurableEmbedding
        (fun y : Fin 5 → ℝ => ∏ j : Fin 5, ψ j (y j)) (Set.univ.pi fun j => Set.Ioo (A j) (B j))
      rw [boxEN_preimage] at hpull
      change ∫ x in boxEN A B, ∏ j : Fin 5, ψ j (toPi5 x j) = _
      rw [hpull]
      have hset : ∫ y in Set.univ.pi (fun j : Fin 5 => Set.Ioo (A j) (B j)), ∏ j : Fin 5, ψ j (y j) =
          ∫ y : Fin 5 → ℝ, ∏ j : Fin 5, ψ j (y j) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          by_contra hne
          exact hy fun j _ => (hψ j).2.2 (subset_tsupport (ψ j) fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0))
      rw [hset]
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin 5 => (volume : Measure ℝ)) (f := fun j t => ψ j t)
      change ∫ y : Fin 5 → ℝ, ∏ j : Fin 5, ψ j (y j) ∂(Measure.pi fun _ : Fin 5 => (volume : Measure ℝ)) = _
      simpa [I] using hpi
    have hi_c : IntegrableOn (fun x => c * ∏ j : Fin 5, ψ j (x j)) (boxEN A B) volume := by
      have hcont : Continuous (fun x : EN 5 => c * ∏ j : Fin 5, ψ j (x j)) :=
        continuous_const.mul (continuous_finsetProd _ fun j _ => (hψ j).1.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
      exact (hcont.integrable_of_hasCompactSupport ((hprod_cs ψ fun j => (hψ j).2.1).mul_left)).integrableOn
    have hi_w := hi_wprod (fun x => ∏ j : Fin 5, ψ j (x j))
      (continuous_finsetProd _ fun j _ => (hψ j).1.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
      (hprod_cs ψ fun j => (hψ j).2.1)
    have hsub : (fun x : EN 5 => (w x - c) * ∏ j : Fin 5, ψ j (x j)) =
        fun x => w x * (∏ j : Fin 5, ψ j (x j)) - c * (∏ j : Fin 5, ψ j (x j)) := by ext x; ring
    rw [hsub, integral_sub hi_w hi_c, hw_eq, hc_eq, sub_self]
  exact hae0.mono fun x hx => sub_eq_zero.mp hx

/-- `B5 \ {0}` is path-connected (hence connected) in `ℝ⁵`. -/
private lemma isConnected_B5_punctured : IsConnected (B5 \ {(0 : EN 5)}) := by
  have hx0 : ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ∈ B5 \ {(0 : EN 5)} := by
    refine ⟨?_, ?_⟩
    · rw [B5, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num
    · intro h0
      have hc := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 5)
      simp at hc
  refine IsPathConnected.isConnected ⟨_, hx0, fun y hy => ?_⟩
  -- Pick coordinate `m ≠ 0` and `m ≠ i_y` (where `y i_y ≠ 0`); connect `x₀ → (1/2) e_m → y`!
  have hex_iy : ∃ i : Fin 5, y i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hy.2 (by ext i; exact hall i)
  obtain ⟨iy, hiy⟩ := hex_iy
  have hex_m : ∃ m : Fin 5, m ≠ 0 ∧ m ≠ iy := by
    fin_cases iy
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨m, hm0, hmiy⟩ := hex_m
  let x₀ : EN 5 := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  let xm : EN 5 := (1 / 2 : ℝ) • EuclideanSpace.single m (1 : ℝ)
  have hxm_mem : xm ∈ B5 \ {(0 : EN 5)} := by
    refine ⟨?_, fun h0 => ?_⟩
    · rw [B5, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num
    · have hc := congrFun (congrArg WithLp.ofLp h0) m; simp [xm] at hc
  have hseg : ∀ (a b : EN 5) (ia ib : Fin 5), a ∈ B5 → b ∈ B5 →
      a ia ≠ 0 → b ia = 0 → b ib ≠ 0 → JoinedIn (B5 \ {(0 : EN 5)}) a b := by
    intro a b ia ib ha hb ha_ne hbia hb_ne
    refine ⟨{
      toFun := fun t : unitInterval => (1 - (t : ℝ)) • a + (t : ℝ) • b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }, fun t => ⟨?_, ?_⟩⟩
    · exact (convex_ball (0 : EN 5) 1) ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    · intro h0
      rw [Set.mem_singleton_iff] at h0
      change (1 - (t : ℝ)) • a + (t : ℝ) • b = 0 at h0
      by_cases ht : (t : ℝ) = 1
      · rw [ht, sub_self, zero_smul, one_smul, zero_add] at h0
        exact hb_ne (by rw [h0]; rfl)
      · have hc := congrFun (congrArg WithLp.ofLp h0) ia
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hbia, mul_zero, add_zero] at hc
        rcases mul_eq_zero.mp hc with h1 | h2
        · exact ht (by linarith)
        · exact ha_ne h2
  have hj1 : JoinedIn (B5 \ {(0 : EN 5)}) x₀ xm :=
    hseg x₀ xm 0 m hx0.1 hxm_mem.1 (by simp [x₀]) (by simp [xm, hm0.symm]) (by simp [xm])
  have hj2 : JoinedIn (B5 \ {(0 : EN 5)}) y xm :=
    hseg y xm iy m hy.1 hxm_mem.1 hiy (by simp [xm, hmiy.symm]) (by simp [xm])
  exact hj1.trans hj2.symm

private def Ann (r₀ : ℝ) : Set (EN 5) := {x : EN 5 | r₀ < ‖x‖ ∧ ‖x‖ < 1 - r₀}

private lemma Ann_meas (r₀ : ℝ) : MeasurableSet (Ann r₀) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

private lemma Ann_sub {r₀ : ℝ} (hr₀ : 0 < r₀) : Ann r₀ ⊆ B5 := fun _ hx => by
  simp only [B5, Metric.mem_ball, dist_zero_right]; linarith [hx.2]

private lemma gFun_mu0_pos : ∀ x ∈ B5, 0 < gFun (muRoot 0) x := fun x hx => by
  unfold gFun
  have hμ₀ : 0 < muRoot 0 := muRoot_pos 0
  by_cases hx0 : x = 0
  · rw [if_pos hx0]; positivity
  · rw [if_neg hx0]; unfold gRad
    have hnr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx1 : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hx
    exact div_pos (sin_sub_mul_cos_pos_of_lt_muRoot0 (mul_pos hμ₀ hnr) (by nlinarith)) (pow_pos hnr 3)

/-- Step 1–2 of ground-state Rayleigh inequality: annulus lower bound for every test function `φ`. -/
private lemma gs_annulus_test (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀2 : r₀ < 1 / 2)
    (φ : EN 5 → ℝ) (hφ : IsTestFunOn B5 φ) :
    ∑ j : Fin 5, ∫ x in Ann r₀, (pderiv j φ x - (dgFun (muRoot 0) j x / gFun (muRoot 0) x) * φ x) ^ 2 ≤
    (∑ j : Fin 5, ∫ x in B5, (pderiv j φ x) ^ 2) - (muRoot 0) ^ 2 * ∫ x in B5, (φ x) ^ 2 := by
  classical
  let μ₀ := muRoot 0
  have hμ₀ : 0 < μ₀ := muRoot_pos 0
  let g₁ := gFun μ₀
  let dg₁ := dgFun μ₀
  have hg₁_pos : ∀ x ∈ B5, 0 < g₁ x := gFun_mu0_pos
  have hAnn_meas : ∀ r : ℝ, MeasurableSet (Ann r) := Ann_meas
  have hAnn_sub : ∀ r : ℝ, 0 < r → Ann r ⊆ B5 := fun _ hr => Ann_sub hr
  -- Step 1: Ground-state identity on any `φ` with `IsTestFunOn B5 φ` and `∀ x, ‖x‖ < η → φ x = 0`.
  have hgs_test_cut : ∀ (η : ℝ) (hη : 0 < η) (φ : EN 5 → ℝ), IsTestFunOn B5 φ →
      (∀ x : EN 5, ‖x‖ < η → φ x = 0) →
      (∑ j : Fin 5, ∫ x in B5, (pderiv j φ x) ^ 2) - μ₀ ^ 2 * ∫ x in B5, (φ x) ^ 2 =
      ∑ j : Fin 5, ∫ x in B5, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 := by
    intro η hη φ hφ hφ0
    have hsupp_ne0 : ∀ x ∈ tsupport φ, x ≠ 0 := fun x hx h0 => by
      have hnot : (0 : EN 5) ∉ tsupport φ :=
        notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun y hy =>
            hφ0 y (by simpa [Metric.mem_ball, dist_zero_right] using hy))
      exact hnot (h0 ▸ hx)
    have hsupp_pos : ∀ x ∈ tsupport φ, 0 < g₁ x := fun x hx => hg₁_pos x (hφ.2.2 hx)
    let ψ : EN 5 → ℝ := fun x => if x ∈ B5 then (φ x) ^ 2 / g₁ x else 0
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ tsupport φ
      · have hB : x ∈ B5 := hφ.2.2 hx
        have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (φ y) ^ 2 / g₁ y) x :=
          (hφ.1.pow 2).contDiffAt.div (gFun_contDiffAt (hsupp_ne0 x hx)) (hsupp_pos x hx).ne'
        exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem (B5_isOpen.mem_nhds hB) fun y hy => if_pos hy)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
            have h0 : φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
            dsimp [ψ]; split_ifs <;> simp [h0])
    have hψ_supp : tsupport ψ ⊆ tsupport φ :=
      closure_minimal (t := tsupport φ) (fun x hx => subset_tsupport φ fun h0 =>
        (Function.mem_support.mp hx) (by dsimp [ψ]; split_ifs <;> simp [h0])) isClosed_closure
    have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hφ.2.1 (subset_tsupport ψ |>.trans hψ_supp)
    have hψ_test : IsTestFunOn B5 ψ := ⟨hψ_cd, hψ_cs, hψ_supp.trans hφ.2.2⟩
    have hpd_ψ : ∀ (j : Fin 5) (x : EN 5), pderiv j ψ x =
        if x ∈ B5 then (2 * φ x * pderiv j φ x * g₁ x - (φ x) ^ 2 * dg₁ j x) / (g₁ x) ^ 2 else 0 := by
      intro j x
      by_cases hx : x ∈ tsupport φ
      · have hB : x ∈ B5 := hφ.2.2 hx
        rw [if_pos hB]
        have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
        have hfd_ψ : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using (hψ_cd.differentiable (by simp) x).hasFDerivAt
        have hfd_φ : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using (hφ.1.differentiable (by simp) x).hasFDerivAt
        have hφ_s : HasDerivAt (fun s : ℝ => φ (x + s • EuclideanSpace.single j (1 : ℝ))) (pderiv j φ x) 0 :=
          hfd_φ.comp_hasDerivAt (0 : ℝ) hline
        have hg_s : HasDerivAt (fun s : ℝ => g₁ (x + s • EuclideanSpace.single j (1 : ℝ))) (dg₁ j x) 0 :=
          hasDerivAt_gFun_line μ₀ j (hsupp_ne0 x hx)
        have hq_s := (hφ_s.pow 2).div hg_s (by simpa using (hsupp_pos x hx).ne')
        have hψ_s : HasDerivAt (fun s : ℝ => ψ (x + s • EuclideanSpace.single j (1 : ℝ))) (pderiv j ψ x) 0 := by
          have h := hfd_ψ.comp_hasDerivAt (0 : ℝ) hline
          exact h
        have hev_s : (fun s : ℝ => ψ (x + s • EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
            ((fun s : ℝ => φ (x + s • EuclideanSpace.single j (1 : ℝ))) ^ 2 /
              fun s : ℝ => g₁ (x + s • EuclideanSpace.single j (1 : ℝ))) := by
          have hcont : Continuous (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ)) := by fun_prop
          exact Filter.eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (B5_isOpen.mem_nhds (by simpa using hB)))
            fun s hs => by
              have hs' : x + s • EuclideanSpace.single j (1 : ℝ) ∈ B5 := hs
              simp only [ψ, Pi.div_apply, Pi.pow_apply, if_pos hs']
        have huniq := hψ_s.unique (hq_s.congr_of_eventuallyEq hev_s)
        rw [huniq]
        simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        have hpd0 : pderiv j φ x = 0 := by
          have : x ∉ tsupport (pderiv j φ) := fun h => hx (tsupport_pderiv_subset j h)
          exact notMem_tsupport_iff_eventuallyEq.mp this |>.eq_of_nhds
        have hψ0 : pderiv j ψ x = 0 := by
          have : x ∉ tsupport (pderiv j ψ) := fun h => hx (hψ_supp (tsupport_pderiv_subset j h))
          exact notMem_tsupport_iff_eventuallyEq.mp this |>.eq_of_nhds
        rw [hψ0, h0, hpd0]; split_ifs <;> simp
    -- Pointwise algebraic identity on `B5`:
    have hpt : ∀ (j : Fin 5) (x : EN 5), x ∈ B5 →
        (pderiv j φ x) ^ 2 - (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 =
        dg₁ j x * pderiv j ψ x := fun j x hx => by
      rw [hpd_ψ j x, if_pos hx]
      have hgp : g₁ x ≠ 0 := (hg₁_pos x hx).ne'
      field_simp [hgp]; ring
    -- Apply `gL2_eigen_eq 0` to `ψ`!
    obtain ⟨ψL, gψL, hψ_ae, hgψ_ae, hψ_wg, hψ_H01⟩ := testFun_mem_inH01 hψ_test
    have heig := gL2_eigen_eq 0 ψL hψ_H01
    have hL_eig : dirichletInner B5 (gL2 0) ψL = ∑ j : Fin 5, ∫ x in B5, dg₁ j x * pderiv j ψ x := by
      unfold dirichletInner
      rw [weakGrad_gL2 0, weakGrad_eq_of_hasWeakGradOn hψ_wg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [dgL2_coeFn 0 j, hgψ_ae j] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hR_eig : @inner ℝ L2B _ (gL2 0) ψL = ∫ x in B5, (φ x) ^ 2 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gL2_coeFn 0, hψ_ae, ae_restrict_mem B5_measurable] with x h1 h2 hxB
      simp only [RCLike.inner_apply, conj_trivial, h1, h2, ψ, if_pos hxB]
      have hgp : g₁ x ≠ 0 := (hg₁_pos x hxB).ne'
      change (φ x) ^ 2 / g₁ x * g₁ x = (φ x) ^ 2
      exact div_mul_cancel₀ _ hgp
    have hsum_eig : ∑ j : Fin 5, ∫ x in B5, dg₁ j x * pderiv j ψ x = μ₀ ^ 2 * ∫ x in B5, (φ x) ^ 2 := by
      rw [← hL_eig, ← hR_eig]; exact heig
    have hi_term : ∀ j : Fin 5,
        IntegrableOn (fun x => (pderiv j φ x) ^ 2) B5 volume ∧
        IntegrableOn (fun x => (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2) B5 volume := fun j => by
      have hi1 : IntegrableOn (fun x => (pderiv j φ x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport (contDiff_pderiv hφ.1 j).continuous (hasCompactSupport_pderiv hφ.2.1 j)
      have hcont_q : Continuous (fun x : EN 5 => if x ∈ B5 then (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 else 0) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ tsupport φ
        · have hB : x ∈ B5 := hφ.2.2 hx
          have hc : ContinuousAt (fun y => (pderiv j φ y - (dg₁ j y / g₁ y) * φ y) ^ 2) x :=
            ((contDiff_pderiv hφ.1 j).continuous.continuousAt.sub
              (((dgFun_contDiffAt j (hsupp_ne0 x hx)).continuousAt.div (gFun_contDiffAt (hsupp_ne0 x hx)).continuousAt
                (hsupp_pos x hx).ne').mul hφ.1.continuous.continuousAt)).pow 2
          exact hc.congr (Filter.eventually_of_mem (B5_isOpen.mem_nhds hB) fun y hy => (if_pos hy).symm)
        · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
            have h0 : φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
            have hp0 : pderiv j φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp
              (fun h => hy (tsupport_pderiv_subset j h)) |>.eq_of_nhds
            dsimp only; split_ifs <;> simp [h0, hp0])
      have hcs_q : HasCompactSupport (fun x : EN 5 => if x ∈ B5 then (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 else 0) :=
        HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun x hx => by
          by_contra hnot
          have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds
          have hp0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp
            (fun h => hnot (tsupport_pderiv_subset j h)) |>.eq_of_nhds
          exact (Function.mem_support.mp hx) (by split_ifs <;> simp [h0, hp0])
      have hi2 : IntegrableOn (fun x => (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2) B5 volume :=
        (hcont_q.integrable_of_hasCompactSupport hcs_q).integrableOn.congr_fun (fun x hx => if_pos hx) B5_measurable
      exact ⟨hi1, hi2⟩
    have hdiff_j : ∀ j : Fin 5,
        (∫ x in B5, (pderiv j φ x) ^ 2) - (∫ x in B5, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2) =
        ∫ x in B5, dg₁ j x * pderiv j ψ x := fun j => by
      rw [← integral_sub (hi_term j).1 (hi_term j).2]
      exact setIntegral_congr_fun B5_measurable (fun x hx => hpt j x hx)
    have hsum_diff := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hdiff_j j
    rw [Finset.sum_sub_distrib, hsum_eig] at hsum_diff
    linarith
  -- Step 2: Ground-state lower bound on annulus `Ann r₀` for test function `φ`!
  have hgs_annulus_test : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < 1 / 2 → ∀ φ : EN 5 → ℝ, IsTestFunOn B5 φ →
      ∑ j : Fin 5, ∫ x in Ann r₀, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 ≤
      (∑ j : Fin 5, ∫ x in B5, (pderiv j φ x) ^ 2) - μ₀ ^ 2 * ∫ x in B5, (φ x) ^ 2 := by
    intro r₀ hr₀ hr₀2 φ hφ
    have hbd_φ : ∃ Mφ : ℝ, 0 < Mφ ∧ ∀ x : EN 5, |φ x| ≤ Mφ ∧ ∀ j : Fin 5, |pderiv j φ x| ≤ Mφ := by
      obtain ⟨M0, hM0⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
      have hexj : ∀ j : Fin 5, ∃ M : ℝ, ∀ x ∈ tsupport (pderiv j φ), ‖pderiv j φ x‖ ≤ M := fun j =>
        (hasCompactSupport_pderiv hφ.2.1 j).exists_bound_of_continuousOn
          (contDiff_pderiv hφ.1 j).continuous.continuousOn
      choose Mj hMj using hexj
      refine ⟨max (max M0 (∑ j : Fin 5, max (Mj j) 0)) 1, by positivity, fun x => ⟨?_, fun j => ?_⟩⟩
      · by_cases hx : x ∈ tsupport φ
        · exact (Real.norm_eq_abs _ ▸ hM0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
        · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          rw [h0, abs_zero]; positivity
      · by_cases hx : x ∈ tsupport (pderiv j φ)
        · have h1 : |pderiv j φ x| ≤ max (Mj j) 0 := (Real.norm_eq_abs _ ▸ hMj j x hx).trans (le_max_left _ _)
          have h2 : max (Mj j) 0 ≤ ∑ i : Fin 5, max (Mj i) 0 :=
            Finset.single_le_sum (f := fun i => max (Mj i) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
          exact h1.trans (h2.trans ((le_max_right _ _).trans (le_max_left _ _)))
        · have h0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
          rw [h0, abs_zero]; positivity
    obtain ⟨Mφ, hMφ, hφ_le⟩ := hbd_φ
    have hMs := Mstep_pos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K : ℝ := ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) +
        μ₀ ^ 2 * Mφ ^ 2) + 1
    have hK : 0 < K := by dsimp [K]; have := ω4_pos; positivity
    let η : ℝ := min (r₀ / 4) (min (1 / 8) (min 1 (ε / K)))
    have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (lt_min zero_lt_one (div_pos hε hK)))
    have hη_r0 : 2 * η < r₀ := by have : η ≤ r₀ / 4 := min_le_left _ _; linarith
    have hη4 : η < 1 / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hη1 : η ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hηε : η ≤ ε / K := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    let φη : EN 5 → ℝ := fun x => originCut η x * φ x
    have hφη_test : IsTestFunOn B5 φη :=
      ⟨(originCut_contDiff hη_pos).mul hφ.1, hφ.2.1.mul_left,
        (closure_minimal (t := tsupport φ) (fun x hx => subset_tsupport φ fun h0 =>
          (Function.mem_support.mp hx) (by simp [φη, h0])) isClosed_closure).trans hφ.2.2⟩
    have hφη0 : ∀ x : EN 5, ‖x‖ < η → φη x = 0 := fun x hx => by
      dsimp [φη]; rw [originCut_eq_zero hη_pos hx.le, zero_mul]
    have hpd_φη : ∀ (j : Fin 5) (x : EN 5), pderiv j φη x =
        pderiv j (originCut η) x * φ x + originCut η x * pderiv j φ x := fun j x => by
      have hd : HasFDerivAt φη _ x := ((originCut_contDiff hη_pos).differentiable (by simp) x).hasFDerivAt.mul
        (hφ.1.differentiable (by simp) x).hasFDerivAt
      unfold pderiv; rw [hd.fderiv]; simp; ring
    have hgs := hgs_test_cut η hη_pos φη hφη_test hφη0
    have hAnn_le : ∑ j : Fin 5, ∫ x in Ann r₀, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 ≤
        ∑ j : Fin 5, ∫ x in B5, (pderiv j φη x - (dg₁ j x / g₁ x) * φη x) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have heq_Ann : ∫ x in Ann r₀, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2 =
          ∫ x in Ann r₀, (pderiv j φη x - (dg₁ j x / g₁ x) * φη x) ^ 2 := by
        refine setIntegral_congr_fun (hAnn_meas r₀) fun x hx => ?_
        have hge : 2 * η ≤ ‖x‖ := by linarith [hx.1]
        rw [hpd_φη j x, (pderiv_originCut_bound hη_pos j x).1 (Or.inr hge), originCut_eq_one hη_pos hge]
        dsimp [φη]; rw [originCut_eq_one hη_pos hge]; ring
      rw [heq_Ann]
      -- Integrability of `(pderiv j φη - (dg₁ j / g₁) * φη)^2` on `B5` (vanishes on `ball 0 η`!)
      have hsupp_ne0 : ∀ x ∈ tsupport φη, x ≠ 0 := fun x hx h0 => by
        have hnot : (0 : EN 5) ∉ tsupport φη := notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)) fun y hy =>
            hφη0 y (by simpa [Metric.mem_ball, dist_zero_right] using hy))
        exact hnot (h0 ▸ hx)
      have hcont_q : Continuous (fun x : EN 5 => if x ∈ B5 then (pderiv j φη x - (dg₁ j x / g₁ x) * φη x) ^ 2 else 0) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ tsupport φη
        · have hB : x ∈ B5 := hφη_test.2.2 hx
          have hc : ContinuousAt (fun y => (pderiv j φη y - (dg₁ j y / g₁ y) * φη y) ^ 2) x :=
            ((contDiff_pderiv hφη_test.1 j).continuous.continuousAt.sub
              (((dgFun_contDiffAt j (hsupp_ne0 x hx)).continuousAt.div (gFun_contDiffAt (hsupp_ne0 x hx)).continuousAt
                (hg₁_pos x hB).ne').mul hφη_test.1.continuous.continuousAt)).pow 2
          exact hc.congr (Filter.eventually_of_mem (B5_isOpen.mem_nhds hB) fun y hy => (if_pos hy).symm)
        · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
            have h0 : φη y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
            have hp0 : pderiv j φη y = 0 := notMem_tsupport_iff_eventuallyEq.mp
              (fun h => hy (tsupport_pderiv_subset j h)) |>.eq_of_nhds
            dsimp only; split_ifs <;> simp [h0, hp0])
      have hcs_q : HasCompactSupport (fun x : EN 5 => if x ∈ B5 then (pderiv j φη x - (dg₁ j x / g₁ x) * φη x) ^ 2 else 0) :=
        HasCompactSupport.of_support_subset_isCompact hφη_test.2.1 fun x hx => by
          by_contra hnot
          have h0 : φη x = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds
          have hp0 : pderiv j φη x = 0 := notMem_tsupport_iff_eventuallyEq.mp
            (fun h => hnot (tsupport_pderiv_subset j h)) |>.eq_of_nhds
          exact (Function.mem_support.mp hx) (by split_ifs <;> simp [h0, hp0])
      have hi_q : IntegrableOn (fun x => (pderiv j φη x - (dg₁ j x / g₁ x) * φη x) ^ 2) B5 volume :=
        (hcont_q.integrable_of_hasCompactSupport hcs_q).integrableOn.congr_fun (fun x hx => if_pos hx) B5_measurable
      exact setIntegral_mono_set hi_q (ae_of_all _ fun _ => sq_nonneg _) (hAnn_sub r₀ hr₀).eventuallyLE
    -- Bound the difference between `φη` and `φ` in `H¹(B5)` on `ball 0 (2η)`!
    have hball_sub : Metric.ball (0 : EN 5) (2 * η) ⊆ B5 := fun x hx => by
      simp only [B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
    have hvol_in : ∫ x in B5, (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x =
        ω4 * (32 / 5) * η ^ 5 := by
      rw [setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hball_sub]
      have hr := integral_ball_radial (R := 2 * η) (by linarith) (by linarith) (fun _ => (1 : ℝ))
      rw [hr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * η)]
      simp only [mul_one, integral_pow]; norm_num; ring
    have hi_ind : IntegrableOn ((Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ))) B5 volume :=
      (integrableOn_const (hs := B5_vol_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
    have hη_ge1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have hgrad_diff : ∀ j : Fin 5,
        (∫ x in B5, (pderiv j φη x) ^ 2) - (∫ x in B5, (pderiv j φ x) ^ 2) ≤
        (((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2) * (ω4 * (32 / 5) * η ^ 5) := fun j => by
      have hi1 : IntegrableOn (fun x => (pderiv j φη x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport (contDiff_pderiv hφη_test.1 j).continuous (hasCompactSupport_pderiv hφη_test.2.1 j)
      have hi2 : IntegrableOn (fun x => (pderiv j φ x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport (contDiff_pderiv hφ.1 j).continuous (hasCompactSupport_pderiv hφ.2.1 j)
      rw [← integral_sub hi1 hi2]
      calc ∫ x in B5, ((pderiv j φη x) ^ 2 - (pderiv j φ x) ^ 2)
          ≤ ∫ x in B5, (((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2) *
              (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x := by
            refine integral_mono_ae (hi1.sub hi2) (hi_ind.const_mul _)
              ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x _ => ?_))
            dsimp only
            by_cases h2 : ‖x‖ < 2 * η
            · have hm : x ∈ Metric.ball (0 : EN 5) (2 * η) := by simpa [Metric.mem_ball, dist_zero_right] using h2
              rw [Set.indicator_of_mem hm, mul_one]
              have hd_bd : |pderiv j φη x - pderiv j φ x| ≤ (2 * Mφ + Mφ * Mstep) / η := by
                rw [hpd_φη j x]
                have hrw : pderiv j (originCut η) x * φ x + originCut η x * pderiv j φ x - pderiv j φ x =
                    pderiv j (originCut η) x * φ x - (1 - originCut η x) * pderiv j φ x := by ring
                rw [hrw]
                have h1m : |1 - originCut η x| ≤ 1 := by
                  rw [abs_of_nonneg (by linarith [originCut_le_one η x])]; linarith [originCut_nonneg η x]
                calc |pderiv j (originCut η) x * φ x - (1 - originCut η x) * pderiv j φ x|
                    ≤ |pderiv j (originCut η) x * φ x| + |(1 - originCut η x) * pderiv j φ x| := abs_sub _ _
                  _ = |pderiv j (originCut η) x| * |φ x| + |1 - originCut η x| * |pderiv j φ x| := by
                      rw [abs_mul, abs_mul]
                  _ ≤ (Mstep / η) * Mφ + 1 * Mφ := add_le_add
                      (mul_le_mul (pderiv_originCut_bound hη_pos j x).2 (hφ_le x).1 (abs_nonneg _) (by positivity))
                      (mul_le_mul h1m ((hφ_le x).2 j) (abs_nonneg _) zero_le_one)
                  _ ≤ (Mstep / η) * Mφ + (2 * Mφ) * (1 / η) := by
                      have : 1 * Mφ ≤ 2 * Mφ := by linarith
                      exact add_le_add le_rfl (this.trans (le_mul_of_one_le_right (by positivity) hη_ge1))
                  _ = (2 * Mφ + Mφ * Mstep) / η := by ring
              have halg : (pderiv j φη x) ^ 2 - (pderiv j φ x) ^ 2 =
                  (pderiv j φη x - pderiv j φ x) ^ 2 + 2 * pderiv j φ x * (pderiv j φη x - pderiv j φ x) := by ring
              rw [halg]
              have ht1 : (pderiv j φη x - pderiv j φ x) ^ 2 ≤ (2 * Mφ + Mφ * Mstep) ^ 2 / η ^ 2 := by
                rw [← sq_abs, ← div_pow]
                exact sq_le_sq' (by linarith [abs_nonneg (pderiv j φη x - pderiv j φ x),
                  show 0 ≤ (2 * Mφ + Mφ * Mstep) / η by positivity]) hd_bd
              have ht2 : 2 * pderiv j φ x * (pderiv j φη x - pderiv j φ x) ≤
                  (2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2 := by
                calc 2 * pderiv j φ x * (pderiv j φη x - pderiv j φ x)
                    ≤ |2 * pderiv j φ x * (pderiv j φη x - pderiv j φ x)| := le_abs_self _
                  _ = 2 * |pderiv j φ x| * |pderiv j φη x - pderiv j φ x| := by
                      rw [abs_mul, abs_mul, abs_of_pos two_pos]
                  _ ≤ 2 * Mφ * ((2 * Mφ + Mφ * Mstep) / η) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left ((hφ_le x).2 j) zero_le_two) hd_bd (abs_nonneg _) (by positivity)
                  _ ≤ (2 * Mφ * ((2 * Mφ + Mφ * Mstep) / η)) * (1 / η) :=
                      le_mul_of_one_le_right (by positivity) hη_ge1
                  _ = (2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2 := by ring
              linarith [show ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2 =
                (2 * Mφ + Mφ * Mstep) ^ 2 / η ^ 2 + (2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2 by ring]
            · push Not at h2
              have hnot : x ∉ Metric.ball (0 : EN 5) (2 * η) := by
                simpa [Metric.mem_ball, dist_zero_right, not_lt] using h2
              rw [Set.indicator_of_notMem hnot, mul_zero, hpd_φη j x,
                (pderiv_originCut_bound hη_pos j x).1 (Or.inr h2), originCut_eq_one hη_pos h2]
              simp
        _ = (((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2) * (ω4 * (32 / 5) * η ^ 5) := by
            rw [integral_const_mul, hvol_in]
    have hval_diff : (∫ x in B5, (φ x) ^ 2) - (∫ x in B5, (φη x) ^ 2) ≤ Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5) := by
      have hi1 : IntegrableOn (fun x => (φ x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport hφ.1.continuous hφ.2.1
      have hi2 : IntegrableOn (fun x => (φη x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport hφη_test.1.continuous hφη_test.2.1
      rw [← integral_sub hi1 hi2]
      calc ∫ x in B5, ((φ x) ^ 2 - (φη x) ^ 2)
          ≤ ∫ x in B5, Mφ ^ 2 * (Metric.ball (0 : EN 5) (2 * η)).indicator (fun _ => (1 : ℝ)) x := by
            refine integral_mono_ae (hi1.sub hi2) (hi_ind.const_mul _)
              ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x _ => ?_))
            dsimp only
            by_cases h2 : ‖x‖ < 2 * η
            · have hm : x ∈ Metric.ball (0 : EN 5) (2 * η) := by simpa [Metric.mem_ball, dist_zero_right] using h2
              rw [Set.indicator_of_mem hm, mul_one]
              have hsq : (φ x) ^ 2 ≤ Mφ ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (φ x)]) (hφ_le x).1
              linarith [sq_nonneg (φη x)]
            · push Not at h2
              have hnot : x ∉ Metric.ball (0 : EN 5) (2 * η) := by
                simpa [Metric.mem_ball, dist_zero_right, not_lt] using h2
              rw [Set.indicator_of_notMem hnot, mul_zero]; dsimp [φη]; rw [originCut_eq_one hη_pos h2]; simp
        _ = Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5) := by rw [integral_const_mul, hvol_in]
    have hsum_gd := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_diff j
    rw [Finset.sum_sub_distrib] at hsum_gd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum_gd
    have hη3 : η ^ 3 ≤ η := by
      calc η ^ 3 = η * η ^ 2 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη_pos.le hη1) hη_pos.le
        _ = η := mul_one η
    have hη5 : η ^ 5 ≤ η := by
      calc η ^ 5 = η * η ^ 4 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη_pos.le hη1) hη_pos.le
        _ = η := mul_one η
    have hdiv_g : 5 * ((((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)) / η ^ 2) *
        (ω4 * (32 / 5) * η ^ 5)) =
        (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η ^ 3 := by
      field_simp [hη_pos.ne']
    rw [hdiv_g] at hsum_gd
    have herr_le : (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η ^ 3 +
        μ₀ ^ 2 * (Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5)) ≤ ε := by
      have hω := ω4_pos
      have h1 : (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η ^ 3 +
          μ₀ ^ 2 * (Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5)) ≤ (K - 1) * η := by
        have ha : (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η ^ 3 ≤
            (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η :=
          mul_le_mul_of_nonneg_left hη3 (by positivity)
        have hb : μ₀ ^ 2 * (Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5)) ≤
            (ω4 * (32 / 5) * (μ₀ ^ 2 * Mφ ^ 2)) * η := by
          calc μ₀ ^ 2 * (Mφ ^ 2 * (ω4 * (32 / 5) * η ^ 5))
              = (ω4 * (32 / 5) * (μ₀ ^ 2 * Mφ ^ 2)) * η ^ 5 := by ring
            _ ≤ (ω4 * (32 / 5) * (μ₀ ^ 2 * Mφ ^ 2)) * η := mul_le_mul_of_nonneg_left hη5 (by positivity)
        have hK1 : (K - 1) * η =
            (ω4 * (32 / 5) * (5 * ((2 * Mφ + Mφ * Mstep) ^ 2 + 2 * Mφ * (2 * Mφ + Mφ * Mstep)))) * η +
            (ω4 * (32 / 5) * (μ₀ ^ 2 * Mφ ^ 2)) * η := by dsimp [K]; ring
        linarith only [ha, hb, hK1]
      calc _ ≤ (K - 1) * η := h1
        _ ≤ K * η := by linarith only [hη_pos]
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hηε hK.le
        _ = ε := mul_div_cancel₀ ε hK.ne'
    have hval_mul := mul_le_mul_of_nonneg_left hval_diff (sq_nonneg μ₀)
    linarith only [hAnn_le, hgs, hsum_gd, hval_mul, herr_le]
  exact hgs_annulus_test r₀ hr₀ hr₀2 φ hφ

/-- Step 3 of ground-state Rayleigh inequality: pass to arbitrary `u : H01B` on each annulus `Ann r₀`. -/
private lemma gs_annulus_H01 (u : H01B) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀2 : r₀ < 1 / 2) :
    ∑ j : Fin 5, ∫ x in Ann r₀, ((weakGrad B5 u.val j : EN 5 → ℝ) x -
      (dgFun (muRoot 0) j x / gFun (muRoot 0) x) * (u.val : EN 5 → ℝ) x) ^ 2 ≤
    dirichletInner B5 u.val u.val - (muRoot 0) ^ 2 * ‖u.val‖ ^ 2 := by
  classical
  let μ₀ := muRoot 0
  have hμ₀ : 0 < μ₀ := muRoot_pos 0
  let g₁ := gFun μ₀
  let dg₁ := dgFun μ₀
  have hg₁_pos : ∀ x ∈ B5, 0 < g₁ x := gFun_mu0_pos
  have hAnn_meas : ∀ r : ℝ, MeasurableSet (Ann r) := Ann_meas
  have hAnn_sub : ∀ r : ℝ, 0 < r → Ann r ⊆ B5 := fun _ hr => Ann_sub hr
  have hgs_annulus_test := gs_annulus_test
  have hgs_annulus_H01 : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < 1 / 2 →
      ∑ j : Fin 5, ∫ x in Ann r₀, ((weakGrad B5 u.val j : EN 5 → ℝ) x -
        (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2 ≤
      dirichletInner B5 u.val u.val - μ₀ ^ 2 * ‖u.val‖ ^ 2 := by
    intro r₀ hr₀ hr₀2
    -- Positive lower bound `c₀ > 0` for `g₁` on compact `K_r0 := {r₀ ≤ ‖x‖ ≤ 1 - r₀}`!
    let Kr : Set (EN 5) := {x : EN 5 | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1 - r₀}
    have hKr_comp : IsCompact Kr :=
      (isCompact_closedBall (0 : EN 5) (1 - r₀)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
    have hKr_ne : Kr.Nonempty := ⟨(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by
      simp only [Kr, Set.mem_ofPred_eq, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; constructor <;> linarith⟩
    have hKr_cont : ContinuousOn g₁ Kr := fun x hx =>
      (gFun_contDiffAt fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt
    obtain ⟨x_min, hx_min, hmin⟩ := hKr_comp.exists_isMinOn hKr_ne hKr_cont
    have hc0 : 0 < g₁ x_min := hg₁_pos x_min (by simp only [B5, Metric.mem_ball, dist_zero_right]; linarith [hx_min.2])
    let c₀ : ℝ := g₁ x_min
    let Mr : ℝ := (μ₀ ^ 5 / 15) / c₀
    have hMr_nn : 0 ≤ Mr := by positivity
    have hratio_bd : ∀ (j : Fin 5) (x : EN 5), x ∈ Ann r₀ → |dg₁ j x / g₁ x| ≤ Mr := fun j x hx => by
      have hxK : x ∈ Kr := ⟨hx.1.le, hx.2.le⟩
      have hge : c₀ ≤ g₁ x := hmin hxK
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hc0 hge)]
      exact div_le_div₀ (by positivity) (abs_dgFun_le hμ₀ j (hAnn_sub r₀ hr₀ hx)) hc0 hge
    have hratio_meas : ∀ j : Fin 5, AEStronglyMeasurable (fun x : EN 5 => dg₁ j x / g₁ x) (volume.restrict (Ann r₀)) := fun j =>
      (ContinuousOn.div (fun x hx => (dgFun_contDiffAt j fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt)
        (fun x hx => (gFun_contDiffAt fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt)
        (fun x hx => (hg₁_pos x (hAnn_sub r₀ hr₀ hx)).ne')).aestronglyMeasurable (hAnn_meas r₀)
    -- Show `LHS ≤ RHS + ε` for every `ε > 0` by approximating `u` in `H¹(B5)` with `φ`!
    obtain ⟨gu, hgu, hau⟩ := u.mem
    have hgu_eq : gu = weakGrad B5 u.val := (weakGrad_eq_of_hasWeakGradOn hgu).symm
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let C : ℝ := 10 * (1 + Mr) ^ 2 * (‖u‖ + 1) + 5 * (2 * ‖u‖ + 1) + μ₀ ^ 2 * (2 * ‖u‖ + 1) + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let δ : ℝ := min 1 (ε / C)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hC)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / C := min_le_right _ _
    obtain ⟨φ, hφ, hδ_lt⟩ := hau δ hδ
    obtain ⟨φL, gφL, hφ_ae, hgφ_ae, _, _⟩ := testFun_mem_inH01 hφ
    have hu_d : ‖u.val - φL‖ < δ := by
      have hsq : ‖u.val - φL‖ ^ 2 < δ ^ 2 := by
        have h1 : ‖u.val - φL‖ ^ 2 = ∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 := by
          rw [l2_norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub u.val φL, hφ_ae] with x hs hφx
          rw [hs, Pi.sub_apply, hφx]
        have hnn : 0 ≤ ∑ j : Fin 5, ∫ x in B5, ((gu j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => integral_nonneg (μ := μB) fun _ => sq_nonneg _
        linarith only [h1, hnn, hδ_lt]
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq
    have hg_d : ∀ j : Fin 5, ‖weakGrad B5 u.val j - gφL j‖ < δ := fun j => by
      have hsq : ‖weakGrad B5 u.val j - gφL j‖ ^ 2 < δ ^ 2 := by
        have h1 : ‖weakGrad B5 u.val j - gφL j‖ ^ 2 =
            ∫ x in B5, ((gu j : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 := by
          rw [← hgu_eq, l2_norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (gu j) (gφL j), hgφ_ae j] with x hs hgx
          rw [hs, Pi.sub_apply, hgx]; rfl
        have hsingle := Finset.single_le_sum (f := fun i : Fin 5 => ∫ x in B5, ((gu i : EN 5 → ℝ) x - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)
          (fun _ _ => integral_nonneg (μ := μB) fun _ => sq_nonneg _) (Finset.mem_univ j)
        have hnn : 0 ≤ ∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 := integral_nonneg (μ := μB) fun _ => sq_nonneg _
        linarith only [h1, hsingle, hnn, hδ_lt]
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq
    have hnorm_gj_le : ∀ j : Fin 5, ‖weakGrad B5 u.val j‖ ≤ ‖u‖ := fun j => by
      have hsq : ‖weakGrad B5 u.val j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [H01B.norm_sq_eq]
        have hs := Finset.single_le_sum (f := fun i : Fin 5 => ‖weakGrad B5 u.val i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        linarith only [hs, sq_nonneg ‖u.val‖]
      exact le_of_sq_le_sq hsq (norm_nonneg u)
    -- Compare `‖gφL j‖² - ‖weakGrad j‖²` and `‖u.val‖² - ‖φL‖²`
    have hdiff_grad_j : ∀ j : Fin 5,
        (∫ x in B5, (pderiv j φ x) ^ 2) - ‖weakGrad B5 u.val j‖ ^ 2 ≤ (2 * ‖u‖ + 1) * δ := fun j => by
      have h1 : ∫ x in B5, (pderiv j φ x) ^ 2 = ‖gφL j‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hgφ_ae j] with x hx
        rw [hx]
      rw [h1]
      have htri : ‖gφL j‖ ≤ ‖weakGrad B5 u.val j‖ + ‖weakGrad B5 u.val j - gφL j‖ := by
        have heq : gφL j = weakGrad B5 u.val j - (weakGrad B5 u.val j - gφL j) := by abel
        conv_lhs => rw [heq]
        exact norm_sub_le _ _
      have hle : ‖gφL j‖ ≤ ‖weakGrad B5 u.val j‖ + δ := by linarith only [htri, hg_d j]
      have hsq1 : ‖gφL j‖ ^ 2 ≤ (‖weakGrad B5 u.val j‖ + δ) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hle
      have hδ2 : δ ^ 2 ≤ δ := by
        calc δ ^ 2 = δ * δ := sq δ
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
          _ = δ := mul_one δ
      have h2g : 2 * ‖weakGrad B5 u.val j‖ * δ ≤ 2 * ‖u‖ * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hnorm_gj_le j]) hδ.le
      have hexp : (‖weakGrad B5 u.val j‖ + δ) ^ 2 = ‖weakGrad B5 u.val j‖ ^ 2 + 2 * ‖weakGrad B5 u.val j‖ * δ + δ ^ 2 := by ring
      linarith only [hsq1, hδ2, h2g, hexp]
    have hdiff_val : ‖u.val‖ ^ 2 - (∫ x in B5, (φ x) ^ 2) ≤ (2 * ‖u‖ + 1) * δ := by
      have h1 : ∫ x in B5, (φ x) ^ 2 = ‖φL‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae] with x hx
        rw [hx]
      rw [h1]
      have htri : ‖u.val‖ ≤ ‖φL‖ + δ := by
        have heq : u.val = φL + (u.val - φL) := by abel
        have hadd : ‖u.val‖ ≤ ‖φL‖ + ‖u.val - φL‖ := by
          conv_lhs => rw [heq]
          exact norm_add_le _ _
        linarith only [hadd, hu_d]
      have hsq_le : ‖u.val‖ ^ 2 - ‖φL‖ ^ 2 ≤ 2 * ‖u.val‖ * δ := by
        by_cases hle : ‖u.val‖ ≤ ‖φL‖
        · have hsq1 : ‖u.val‖ ^ 2 ≤ ‖φL‖ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hle
          have hnn : 0 ≤ 2 * ‖u.val‖ * δ := by positivity
          linarith only [hsq1, hnn]
        · push Not at hle
          have h1' : ‖u.val‖ - ‖φL‖ ≤ δ := by linarith only [htri]
          have h2' : ‖u.val‖ + ‖φL‖ ≤ 2 * ‖u.val‖ := by linarith only [hle]
          have hmul := mul_le_mul h1' h2' (by positivity) hδ.le
          have hdiff_eq : (‖u.val‖ - ‖φL‖) * (‖u.val‖ + ‖φL‖) = ‖u.val‖ ^ 2 - ‖φL‖ ^ 2 := by ring
          linarith only [hmul, hdiff_eq]
      have hval_le : 2 * ‖u.val‖ * δ ≤ (2 * ‖u‖ + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [H01B.val_norm_le u]) hδ.le
      linarith only [hsq_le, hval_le]
    -- Compare the annulus term for `u` vs `φ`!
    have hAnn_diff_j : ∀ j : Fin 5,
        (∫ x in Ann r₀, ((weakGrad B5 u.val j : EN 5 → ℝ) x - (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2) -
        (∫ x in Ann r₀, (pderiv j φ x - (dg₁ j x / g₁ x) * φ x) ^ 2) ≤
        (2 * (1 + Mr) ^ 2 * (‖u‖ + 1)) * δ := fun j => by
      let f_u : EN 5 → ℝ := fun x => (weakGrad B5 u.val j : EN 5 → ℝ) x - (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x
      let f_φ : EN 5 → ℝ := fun x => pderiv j φ x - (dg₁ j x / g₁ x) * φ x
      have hmem_u : MemLp f_u 2 (volume.restrict (Ann r₀)) := by
        have h1 : MemLp (weakGrad B5 u.val j : EN 5 → ℝ) 2 (volume.restrict (Ann r₀)) :=
          (Lp.memLp (weakGrad B5 u.val j)).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)
        have h2 : MemLp (fun x => (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) 2 (volume.restrict (Ann r₀)) :=
          memLp_bdd_mul ((Lp.memLp u.val).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)) (hratio_meas j)
            ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => hratio_bd j x hx))
        exact h1.sub h2
      have hmem_φ : MemLp f_φ 2 (volume.restrict (Ann r₀)) := by
        have h1 : MemLp (pderiv j φ) 2 (volume.restrict (Ann r₀)) :=
          ((Lp.memLp (gφL j)).ae_eq (hgφ_ae j)).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)
        have h2 : MemLp (fun x => (dg₁ j x / g₁ x) * φ x) 2 (volume.restrict (Ann r₀)) :=
          memLp_bdd_mul (((Lp.memLp φL).ae_eq hφ_ae).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl))
            (hratio_meas j) ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => hratio_bd j x hx))
        exact h1.sub h2
      have hnorm_toLp_sq : ∀ (g : EN 5 → ℝ) (hg : MemLp g 2 (volume.restrict (Ann r₀))),
          ‖hg.toLp g‖ ^ 2 = ∫ x in Ann r₀, (g x) ^ 2 := fun g hg => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, conj_trivial, hx, sq]
      let Fu : Lp ℝ 2 (volume.restrict (Ann r₀)) := hmem_u.toLp f_u
      let Fφ : Lp ℝ 2 (volume.restrict (Ann r₀)) := hmem_φ.toLp f_φ
      have hFu_sq : ‖Fu‖ ^ 2 = ∫ x in Ann r₀, (f_u x) ^ 2 := hnorm_toLp_sq f_u hmem_u
      have hFφ_sq : ‖Fφ‖ ^ 2 = ∫ x in Ann r₀, (f_φ x) ^ 2 := hnorm_toLp_sq f_φ hmem_φ
      have hFu_bd : ‖Fu‖ ≤ (1 + Mr) * (‖u‖ + 1) := by
        have h1m : MemLp (weakGrad B5 u.val j : EN 5 → ℝ) 2 (volume.restrict (Ann r₀)) :=
          (Lp.memLp (weakGrad B5 u.val j)).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)
        have h2m : MemLp (fun x => (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) 2 (volume.restrict (Ann r₀)) :=
          memLp_bdd_mul ((Lp.memLp u.val).mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)) (hratio_meas j)
            ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => hratio_bd j x hx))
        have hFu_sub : Fu = h1m.toLp _ - h2m.toLp _ := by
          apply Lp.ext
          filter_upwards [hmem_u.coeFn_toLp, Lp.coeFn_sub (h1m.toLp _) (h2m.toLp _), h1m.coeFn_toLp, h2m.coeFn_toLp] with x h0 hs h1 h2
          rw [h0, hs, Pi.sub_apply, h1, h2]
        have h1n : ‖h1m.toLp (weakGrad B5 u.val j : EN 5 → ℝ)‖ ≤ ‖weakGrad B5 u.val j‖ := by
          have hsq1 : ‖h1m.toLp (weakGrad B5 u.val j : EN 5 → ℝ)‖ ^ 2 ≤ ‖weakGrad B5 u.val j‖ ^ 2 := by
            rw [hnorm_toLp_sq _ h1m, l2_norm_sq_eq_integral]
            exact setIntegral_mono_set ((Lp.memLp (weakGrad B5 u.val j)).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _) (hAnn_sub r₀ hr₀).eventuallyLE
          exact le_of_sq_le_sq hsq1 (norm_nonneg _)
        have h2n : ‖h2m.toLp (fun x => (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x)‖ ≤ Mr * ‖u.val‖ := by
          have hsq2' : ‖h2m.toLp (fun x => (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x)‖ ^ 2 ≤ (Mr * ‖u.val‖) ^ 2 := by
            rw [hnorm_toLp_sq _ h2m, mul_pow, l2_norm_sq_eq_integral]
            calc ∫ x in Ann r₀, ((dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2
                ≤ ∫ x in Ann r₀, Mr ^ 2 * ((u.val : EN 5 → ℝ) x) ^ 2 :=
                  integral_mono_ae h2m.integrable_sq
                    (((Lp.memLp u.val).integrable_sq.mono_measure (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)).const_mul (Mr ^ 2))
                    ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => by
                      dsimp only; rw [mul_pow]
                      have hr_sq : (dg₁ j x / g₁ x) ^ 2 ≤ Mr ^ 2 := by
                        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (dg₁ j x / g₁ x)]) (hratio_bd j x hx)
                      exact mul_le_mul_of_nonneg_right hr_sq (sq_nonneg _)))
              _ = Mr ^ 2 * ∫ x in Ann r₀, ((u.val : EN 5 → ℝ) x) ^ 2 := integral_const_mul _ _
              _ ≤ Mr ^ 2 * ∫ x in B5, ((u.val : EN 5 → ℝ) x) ^ 2 :=
                  mul_le_mul_of_nonneg_left (setIntegral_mono_set ((Lp.memLp u.val).integrable_sq)
                    (ae_of_all _ fun _ => sq_nonneg _) (hAnn_sub r₀ hr₀).eventuallyLE) (sq_nonneg Mr)
          exact le_of_sq_le_sq hsq2' (by positivity)
        calc ‖Fu‖ = ‖h1m.toLp _ - h2m.toLp _‖ := by rw [hFu_sub]
          _ ≤ ‖h1m.toLp _‖ + ‖h2m.toLp _‖ := norm_sub_le _ _
          _ ≤ ‖weakGrad B5 u.val j‖ + Mr * ‖u.val‖ := add_le_add h1n h2n
          _ ≤ ‖u‖ + Mr * ‖u‖ := add_le_add (hnorm_gj_le j) (mul_le_mul_of_nonneg_left (H01B.val_norm_le u) hMr_nn)
          _ ≤ (1 + Mr) * (‖u‖ + 1) := by nlinarith only [hMr_nn, norm_nonneg u]
      have hFdiff_tight : ‖Fu - Fφ‖ ≤ (1 + Mr) * δ := by
        have h1m : MemLp (fun x => (weakGrad B5 u.val j : EN 5 → ℝ) x - pderiv j φ x) 2 (volume.restrict (Ann r₀)) :=
          ((Lp.memLp (weakGrad B5 u.val j)).sub ((Lp.memLp (gφL j)).ae_eq (hgφ_ae j))).mono_measure
            (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)
        have h2m : MemLp (fun x => (dg₁ j x / g₁ x) * ((u.val : EN 5 → ℝ) x - φ x)) 2 (volume.restrict (Ann r₀)) :=
          memLp_bdd_mul (((Lp.memLp u.val).sub ((Lp.memLp φL).ae_eq hφ_ae)).mono_measure
            (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)) (hratio_meas j)
            ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => hratio_bd j x hx))
        have hsub : Fu - Fφ = h1m.toLp _ - h2m.toLp _ := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub Fu Fφ, hmem_u.coeFn_toLp, hmem_φ.coeFn_toLp,
            Lp.coeFn_sub (h1m.toLp _) (h2m.toLp _), h1m.coeFn_toLp, h2m.coeFn_toLp] with x hs1 h1 h2 hs2 h3 h4
          rw [hs1, Pi.sub_apply, h1, h2, hs2, Pi.sub_apply, h3, h4]; dsimp [f_u, f_φ]; ring
        have h1n : ‖h1m.toLp _‖ ≤ δ := by
          have hsq1 : ‖h1m.toLp _‖ ^ 2 ≤ δ ^ 2 := by
            rw [hnorm_toLp_sq _ h1m]
            calc ∫ x in Ann r₀, ((weakGrad B5 u.val j : EN 5 → ℝ) x - pderiv j φ x) ^ 2
                ≤ ∫ x in B5, ((weakGrad B5 u.val j : EN 5 → ℝ) x - pderiv j φ x) ^ 2 :=
                  setIntegral_mono_set (((Lp.memLp (weakGrad B5 u.val j)).sub ((Lp.memLp (gφL j)).ae_eq (hgφ_ae j))).integrable_sq)
                    (ae_of_all _ fun _ => sq_nonneg _) (hAnn_sub r₀ hr₀).eventuallyLE
              _ = ‖weakGrad B5 u.val j - gφL j‖ ^ 2 := by
                  rw [l2_norm_sq_eq_integral]
                  refine (integral_congr_ae ?_).symm
                  filter_upwards [Lp.coeFn_sub (weakGrad B5 u.val j) (gφL j), hgφ_ae j] with x hs hgx
                  rw [hs, Pi.sub_apply, hgx]
              _ ≤ δ ^ 2 := by
                  simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) (hg_d j).le
          exact le_of_sq_le_sq hsq1 hδ.le
        have h2n : ‖h2m.toLp _‖ ≤ Mr * δ := by
          have hsq2' : ‖h2m.toLp _‖ ^ 2 ≤ (Mr * δ) ^ 2 := by
            rw [hnorm_toLp_sq _ h2m, mul_pow]
            calc ∫ x in Ann r₀, ((dg₁ j x / g₁ x) * ((u.val : EN 5 → ℝ) x - φ x)) ^ 2
                ≤ Mr ^ 2 * ∫ x in Ann r₀, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 := by
                  rw [← integral_const_mul]
                  exact integral_mono_ae h2m.integrable_sq
                    ((((Lp.memLp u.val).sub ((Lp.memLp φL).ae_eq hφ_ae)).integrable_sq.mono_measure
                      (Measure.restrict_mono (hAnn_sub r₀ hr₀) le_rfl)).const_mul (Mr ^ 2))
                    ((ae_restrict_iff' (hAnn_meas r₀)).mpr (ae_of_all _ fun x hx => by
                      dsimp only; rw [mul_pow]
                      have hr_sq : (dg₁ j x / g₁ x) ^ 2 ≤ Mr ^ 2 := by
                        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (dg₁ j x / g₁ x)]) (hratio_bd j x hx)
                      exact mul_le_mul_of_nonneg_right hr_sq (sq_nonneg _)))
              _ ≤ Mr ^ 2 * ∫ x in B5, ((u.val : EN 5 → ℝ) x - φ x) ^ 2 :=
                  mul_le_mul_of_nonneg_left (setIntegral_mono_set (((Lp.memLp u.val).sub ((Lp.memLp φL).ae_eq hφ_ae)).integrable_sq)
                    (ae_of_all _ fun _ => sq_nonneg _) (hAnn_sub r₀ hr₀).eventuallyLE) (sq_nonneg Mr)
              _ = Mr ^ 2 * ‖u.val - φL‖ ^ 2 := by
                  congr 1; rw [l2_norm_sq_eq_integral]
                  refine (integral_congr_ae ?_).symm
                  filter_upwards [Lp.coeFn_sub u.val φL, hφ_ae] with x hs hφx
                  rw [hs, Pi.sub_apply, hφx]
              _ ≤ Mr ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left
                  (by simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hu_d.le) (sq_nonneg Mr)
          exact le_of_sq_le_sq hsq2' (by positivity)
        calc ‖Fu - Fφ‖ = ‖h1m.toLp _ - h2m.toLp _‖ := by rw [hsub]
          _ ≤ ‖h1m.toLp _‖ + ‖h2m.toLp _‖ := norm_sub_le _ _
          _ ≤ δ + Mr * δ := add_le_add h1n h2n
          _ = (1 + Mr) * δ := by ring
      have hFu_tri : ‖Fu‖ ≤ ‖Fφ‖ + ‖Fu - Fφ‖ := by
        have heq : Fu = Fφ + (Fu - Fφ) := by abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      rw [← hFu_sq, ← hFφ_sq]
      have hdiff_sq : ‖Fu‖ ^ 2 - ‖Fφ‖ ^ 2 ≤ 2 * ‖Fu‖ * ‖Fu - Fφ‖ := by
        by_cases hle : ‖Fu‖ ≤ ‖Fφ‖
        · have hsq1 : ‖Fu‖ ^ 2 ≤ ‖Fφ‖ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hle
          have hnn : 0 ≤ 2 * ‖Fu‖ * ‖Fu - Fφ‖ := by positivity
          linarith only [hsq1, hnn]
        · push Not at hle
          have h1' : ‖Fu‖ - ‖Fφ‖ ≤ ‖Fu - Fφ‖ := by linarith only [hFu_tri]
          have h2' : ‖Fu‖ + ‖Fφ‖ ≤ 2 * ‖Fu‖ := by linarith only [hle]
          have hmul := mul_le_mul h1' h2' (by positivity) (norm_nonneg _)
          have hdiff_eq : (‖Fu‖ - ‖Fφ‖) * (‖Fu‖ + ‖Fφ‖) = ‖Fu‖ ^ 2 - ‖Fφ‖ ^ 2 := by ring
          linarith only [hmul, hdiff_eq]
      calc ‖Fu‖ ^ 2 - ‖Fφ‖ ^ 2 ≤ 2 * ‖Fu‖ * ‖Fu - Fφ‖ := hdiff_sq
        _ ≤ 2 * ((1 + Mr) * (‖u‖ + 1)) * ((1 + Mr) * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hFu_bd zero_le_two) hFdiff_tight (norm_nonneg _) (by positivity)
        _ = (2 * (1 + Mr) ^ 2 * (‖u‖ + 1)) * δ := by ring
    have hsum_ann := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hAnn_diff_j j
    have hsum_grad := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdiff_grad_j j
    rw [Finset.sum_sub_distrib] at hsum_ann hsum_grad
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum_ann hsum_grad
    have hdir_eq : dirichletInner B5 u.val u.val = ∑ j : Fin 5, ‖weakGrad B5 u.val j‖ ^ 2 := by
      unfold dirichletInner; exact Finset.sum_congr rfl fun j _ => real_inner_self_eq_norm_sq _
    have hgsφ := hgs_annulus_test r₀ hr₀ hr₀2 φ hφ
    have hval_mul := mul_le_mul_of_nonneg_left hdiff_val (sq_nonneg μ₀)
    have hCδ : (5 * (2 * (1 + Mr) ^ 2 * (‖u‖ + 1)) + 5 * (2 * ‖u‖ + 1) + μ₀ ^ 2 * (2 * ‖u‖ + 1)) * δ ≤ ε := by
      calc (5 * (2 * (1 + Mr) ^ 2 * (‖u‖ + 1)) + 5 * (2 * ‖u‖ + 1) + μ₀ ^ 2 * (2 * ‖u‖ + 1)) * δ
          ≤ C * δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ.le
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hδε hC.le
        _ = ε := mul_div_cancel₀ ε hC.ne'
    linarith only [hsum_ann, hsum_grad, hdir_eq, hgsφ, hval_mul, hCδ]
  exact hgs_annulus_H01 r₀ hr₀ hr₀2

/-- Ground-state Rayleigh inequality and strict simplicity of `λ₀ = -(muRoot 0)²`! -/
lemma ground_state_strict_ineq (u : H01B) (hu : u.val ≠ 0)
    (horth : @inner ℝ L2B _ (ψRad 0) u.val = 0) :
    (muRoot 0) ^ 2 * ‖u.val‖ ^ 2 < dirichletInner B5 u.val u.val := by
  classical
  let μ₀ := muRoot 0
  have hμ₀ : 0 < μ₀ := muRoot_pos 0
  let g₁ := gFun μ₀
  let dg₁ := dgFun μ₀
  have hg₁_pos : ∀ x ∈ B5, 0 < g₁ x := gFun_mu0_pos
  have hAnn_meas : ∀ r : ℝ, MeasurableSet (Ann r) := Ann_meas
  have hAnn_sub : ∀ r : ℝ, 0 < r → Ann r ⊆ B5 := fun _ hr => Ann_sub hr
  have hgs_annulus_H01 := gs_annulus_H01 u
  -- Step 4: Assume by contradiction `dirichletInner B5 u.val u.val ≤ μ₀² * ‖u.val‖²` and derive `u.val = c • ψRad 0`!
  by_contra hnot; push Not at hnot
  have hae_grad : ∀ᵐ x ∂μB, ∀ j : Fin 5, (weakGrad B5 u.val j : EN 5 → ℝ) x = (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x := by
    have hae_n : ∀ (n : ℕ) (j : Fin 5),
        ∀ᵐ x ∂(volume.restrict (Ann (1 / ((n : ℝ) + 3)))),
          (weakGrad B5 u.val j : EN 5 → ℝ) x = (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x := by
      intro n j
      have hr0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      have hr2 : 1 / ((n : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      have hsum0 := hgs_annulus_H01 (1 / ((n : ℝ) + 3)) hr0 hr2
      have hnn : ∀ i : Fin 5, 0 ≤ ∫ x in Ann (1 / ((n : ℝ) + 3)),
          ((weakGrad B5 u.val i : EN 5 → ℝ) x - (dg₁ i x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2 :=
        fun _ => integral_nonneg (μ := volume.restrict (Ann _)) fun _ => sq_nonneg _
      have hint0 : ∫ x in Ann (1 / ((n : ℝ) + 3)),
          ((weakGrad B5 u.val j : EN 5 → ℝ) x - (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 5 => ∫ x in Ann (1 / ((n : ℝ) + 3)),
          ((weakGrad B5 u.val i : EN 5 → ℝ) x - (dg₁ i x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2)
          (fun i _ => hnn i) (Finset.mem_univ j)
        linarith [hnn j]
      -- Integrable nonnegative function with integral 0 vanishes a.e.!
      have hi_sq : IntegrableOn (fun x => ((weakGrad B5 u.val j : EN 5 → ℝ) x -
          (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) ^ 2) (Ann (1 / ((n : ℝ) + 3))) volume := by
        let Kr : Set (EN 5) := {x : EN 5 | 1 / ((n : ℝ) + 3) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 - 1 / ((n : ℝ) + 3)}
        have hKr_comp : IsCompact Kr :=
          (isCompact_closedBall (0 : EN 5) (1 - 1 / ((n : ℝ) + 3))).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
            (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
        have hKr_ne : Kr.Nonempty := ⟨(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by
          simp only [Kr, Set.mem_ofPred_eq, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; constructor <;> linarith⟩
        have hKr_cont : ContinuousOn g₁ Kr := fun x hx =>
          (gFun_contDiffAt fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt
        obtain ⟨xm, hxm, hmin⟩ := hKr_comp.exists_isMinOn hKr_ne hKr_cont
        have hcm : 0 < g₁ xm := hg₁_pos xm (by simp only [B5, Metric.mem_ball, dist_zero_right]; linarith [hxm.2])
        have hrat_m : AEStronglyMeasurable (fun x : EN 5 => dg₁ j x / g₁ x) (volume.restrict (Ann (1 / ((n : ℝ) + 3)))) :=
          (ContinuousOn.div
            (fun x hx => (dgFun_contDiffAt j fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt)
            (fun x hx => (gFun_contDiffAt fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith).continuousAt.continuousWithinAt)
            (fun x hx => (hg₁_pos x (hAnn_sub _ hr0 hx)).ne')).aestronglyMeasurable (hAnn_meas _)
        have h1 : MemLp (weakGrad B5 u.val j : EN 5 → ℝ) 2 (volume.restrict (Ann (1 / ((n : ℝ) + 3)))) :=
          (Lp.memLp (weakGrad B5 u.val j)).mono_measure (Measure.restrict_mono (hAnn_sub _ hr0) le_rfl)
        have h2 : MemLp (fun x => (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x) 2 (volume.restrict (Ann (1 / ((n : ℝ) + 3)))) :=
          memLp_bdd_mul ((Lp.memLp u.val).mono_measure (Measure.restrict_mono (hAnn_sub _ hr0) le_rfl)) hrat_m
            ((ae_restrict_iff' (hAnn_meas _)).mpr (ae_of_all _ fun x hx => by
              rw [abs_div, abs_of_pos (lt_of_lt_of_le hcm (hmin ⟨hx.1.le, hx.2.le⟩))]
              exact div_le_div₀ (by positivity) (abs_dgFun_le hμ₀ j (hAnn_sub _ hr0 hx)) hcm (hmin ⟨hx.1.le, hx.2.le⟩)))
        exact (h1.sub h2).integrable_sq
      have h0_ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi_sq).mp hint0
      exact h0_ae.mono fun x hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [ae_restrict_iff' B5_measurable, ae_iff]
    let Bad : Set (EN 5) := {x : EN 5 | ¬(x ∈ B5 → ∀ j : Fin 5, (weakGrad B5 u.val j : EN 5 → ℝ) x = (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x)}
    have hBad_sub : Bad ⊆ {(0 : EN 5)} ∪ ⋃ (n : ℕ) (j : Fin 5),
        {x ∈ Ann (1 / ((n : ℝ) + 3)) | (weakGrad B5 u.val j : EN 5 → ℝ) x ≠ (dg₁ j x / g₁ x) * (u.val : EN 5 → ℝ) x} := by
      intro x hx
      simp only [Bad, Set.mem_ofPred_eq, Classical.not_imp, not_forall] at hx
      obtain ⟨hxB, j, hj⟩ := hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hnr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hx1 : ‖x‖ < 1 := by simpa [B5, Metric.mem_ball, dist_zero_right] using hxB
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / min ‖x‖ (1 - ‖x‖))
        refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, ⟨?_, hj⟩⟩⟩
        have hmin_pos : 0 < min ‖x‖ (1 - ‖x‖) := lt_min hnr (sub_pos.mpr hx1)
        have hlt : 1 / ((n : ℝ) + 3) < min ‖x‖ (1 - ‖x‖) := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          have h1 := (div_lt_iff₀ hmin_pos).mp hn
          have hexp : min ‖x‖ (1 - ‖x‖) * ((n : ℝ) + 3) = (n : ℝ) * min ‖x‖ (1 - ‖x‖) + 3 * min ‖x‖ (1 - ‖x‖) := by ring
          linarith only [h1, hmin_pos, hexp]
        exact ⟨lt_of_lt_of_le hlt (min_le_left _ _), by linarith [lt_of_lt_of_le hlt (min_le_right _ _)]⟩
    refine measure_mono_null hBad_sub (measure_union_null (measure_singleton _) (measure_iUnion_null fun n => measure_iUnion_null fun j => ?_))
    have h := (ae_restrict_iff' (hAnn_meas (1 / ((n : ℝ) + 3)))).mp (hae_n n j)
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro x hx hmem
    exact hx.2 (hmem hx.1)
  -- Define `w x := u.val x / g₁ x` and prove `w` is a.e. locally constant on every box `Q` with `closure Q ⊆ B5 \ {0}`!
  let w : EN 5 → ℝ := fun x => (u.val : EN 5 → ℝ) x / g₁ x
  have hw_const_box : ∀ (A B : Fin 5 → ℝ), (∀ j, A j < B j) →
      closure (boxEN A B) ⊆ B5 \ {(0 : EN 5)} →
      ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (boxEN A B)), w x = c := by
    intro A B hAB hcl_sub
    have hQ_sub : boxEN A B ⊆ B5 := subset_closure.trans (hcl_sub.trans Set.sdiff_subset)
    have hcl_comp : IsCompact (closure (boxEN A B)) :=
      (isCompact_closedBall (0 : EN 5) 1).of_isClosed_subset isClosed_closure
        (hcl_sub.trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
    have hcl_ne : (closure (boxEN A B)).Nonempty :=
      ⟨WithLp.toLp 2 (fun j => (A j + B j) / 2), subset_closure fun j => ⟨by linarith [hAB j], by linarith [hAB j]⟩⟩
    have hcl_cont : ContinuousOn g₁ (closure (boxEN A B)) := fun x hx =>
      (gFun_contDiffAt (hcl_sub hx).2).continuousAt.continuousWithinAt
    obtain ⟨xm, hxm, hmin⟩ := hcl_comp.exists_isMinOn hcl_ne hcl_cont
    have hcm : 0 < g₁ xm := hg₁_pos xm (hcl_sub hxm).1
    have hw_int : IntegrableOn w (boxEN A B) volume := by
      have hu_int : IntegrableOn (u.val : EN 5 → ℝ) (boxEN A B) volume :=
        ((Lp.memLp u.val).integrable one_le_two).mono_measure (Measure.restrict_mono hQ_sub le_rfl)
      have hinv_meas : AEStronglyMeasurable (fun x : EN 5 => (g₁ x)⁻¹) (volume.restrict (boxEN A B)) :=
        (hcl_cont.inv₀ fun x hx => (hg₁_pos x (hcl_sub hx).1).ne').mono subset_closure |>.aestronglyMeasurable (boxEN_measurable A B)
      refine (integrableOn_mul_bdd hu_int hinv_meas ((ae_restrict_iff' (boxEN_measurable A B)).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hg₁_pos x (hQ_sub hx))]
        exact inv_anti₀ hcm (hmin (subset_closure hx))))).congr_fun (fun x _ => by dsimp [w]; ring) (boxEN_measurable A B)
    refine ae_const_of_weakGrad_zero_box A B hAB hw_int fun j φ hφ => ?_
    let ψ : EN 5 → ℝ := fun x => if x ∈ B5 then φ x / g₁ x else 0
    have hψ_supp : tsupport ψ ⊆ tsupport φ :=
      closure_minimal (t := tsupport φ) (fun x hx => subset_tsupport φ fun h0 =>
        (Function.mem_support.mp hx) (by dsimp [ψ]; split_ifs <;> simp [h0])) isClosed_closure
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ tsupport φ
      · have hB : x ∈ B5 := hQ_sub (hφ.2.2 hx)
        have hne0 : x ≠ 0 := (hcl_sub (subset_closure (hφ.2.2 hx))).2
        have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => φ y / g₁ y) x :=
          hφ.1.contDiffAt.div (gFun_contDiffAt hne0) (hg₁_pos x hB).ne'
        exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem (B5_isOpen.mem_nhds hB) fun y hy => if_pos hy)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
            have h0 : φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
            dsimp [ψ]; split_ifs <;> simp [h0])
    have hψ_test : IsTestFunOn B5 ψ :=
      ⟨hψ_cd, HasCompactSupport.of_support_subset_isCompact hφ.2.1 (subset_tsupport ψ |>.trans hψ_supp),
        hψ_supp.trans (hφ.2.2.trans hQ_sub)⟩
    have hpd_ψ : ∀ x : EN 5, x ∈ B5 →
        pderiv j ψ x = if x ∈ boxEN A B then (pderiv j φ x * g₁ x - φ x * dg₁ j x) / (g₁ x) ^ 2 else 0 := by
      intro x hxB
      by_cases hx : x ∈ tsupport φ
      · have hxQ : x ∈ boxEN A B := hφ.2.2 hx
        rw [if_pos hxQ]
        have hne0 : x ≠ 0 := (hcl_sub (subset_closure hxQ)).2
        have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
        have hfd_ψ : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using (hψ_cd.differentiable (by simp) x).hasFDerivAt
        have hfd_φ : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using (hφ.1.differentiable (by simp) x).hasFDerivAt
        have hφ_s : HasDerivAt (fun s : ℝ => φ (x + s • EuclideanSpace.single j (1 : ℝ))) (pderiv j φ x) 0 :=
          hfd_φ.comp_hasDerivAt (0 : ℝ) hline
        have hg_s : HasDerivAt (fun s : ℝ => g₁ (x + s • EuclideanSpace.single j (1 : ℝ))) (dg₁ j x) 0 :=
          hasDerivAt_gFun_line μ₀ j hne0
        have hq_s := hφ_s.div hg_s (by simpa using (hg₁_pos x hxB).ne')
        have hψ_s : HasDerivAt (fun s : ℝ => ψ (x + s • EuclideanSpace.single j (1 : ℝ))) (pderiv j ψ x) 0 := by
          have h := hfd_ψ.comp_hasDerivAt (0 : ℝ) hline
          exact h
        have hev_s : (fun s : ℝ => ψ (x + s • EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
            ((fun s : ℝ => φ (x + s • EuclideanSpace.single j (1 : ℝ))) /
              fun s : ℝ => g₁ (x + s • EuclideanSpace.single j (1 : ℝ))) := by
          have hcont : Continuous (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ)) := by fun_prop
          exact Filter.eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (B5_isOpen.mem_nhds (by simpa using hxB)))
            fun s hs => by
              have hs' : x + s • EuclideanSpace.single j (1 : ℝ) ∈ B5 := hs
              simp only [ψ, Pi.div_apply, if_pos hs']
        have huniq := hψ_s.unique (hq_s.congr_of_eventuallyEq hev_s)
        rw [huniq]
        simp only [zero_smul, add_zero]
      · have h0 : φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
        have hp0 : pderiv j φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (tsupport_pderiv_subset j h)) |>.eq_of_nhds
        have hψ0 : pderiv j ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hψ_supp (tsupport_pderiv_subset j h))) |>.eq_of_nhds
        rw [hψ0, h0, hp0]; split_ifs <;> simp
    have hwd := hasWeakGradOn_weakGrad u.mem j ψ hψ_test
    have hsum0 : (∫ x in B5, (weakGrad B5 u.val j : EN 5 → ℝ) x * ψ x) +
        (∫ x in B5, (u.val : EN 5 → ℝ) x * pderiv j ψ x) = 0 := by unfold pderiv; linarith
    have hi_wgψ : IntegrableOn (fun x => (weakGrad B5 u.val j : EN 5 → ℝ) x * ψ x) B5 volume := by
      obtain ⟨M, hM⟩ := hψ_test.2.1.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
      exact integrableOn_mul_bdd (C := max M 0) ((Lp.memLp (weakGrad B5 u.val j)).integrable one_le_two) hψ_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ tsupport ψ
          · exact (hM x hx).trans (le_max_left M 0)
          · have h0 : ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
            rw [h0, norm_zero]; exact le_max_right M 0)
    have hi_upψ : IntegrableOn (fun x => (u.val : EN 5 → ℝ) x * pderiv j ψ x) B5 volume := by
      obtain ⟨M, hM⟩ := (hasCompactSupport_pderiv hψ_test.2.1 j).exists_bound_of_continuousOn
        (contDiff_pderiv hψ_cd j).continuous.continuousOn
      exact integrableOn_mul_bdd (C := max M 0) ((Lp.memLp u.val).integrable one_le_two) (contDiff_pderiv hψ_cd j).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ tsupport (pderiv j ψ)
          · exact (hM x hx).trans (le_max_left M 0)
          · have h0 : pderiv j ψ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
            rw [h0, norm_zero]; exact le_max_right M 0)
    rw [← integral_add hi_wgψ hi_upψ] at hsum0
    have hcongr_B5 : ∫ x in B5, ((weakGrad B5 u.val j : EN 5 → ℝ) x * ψ x + (u.val : EN 5 → ℝ) x * pderiv j ψ x) =
        ∫ x in B5, (boxEN A B).indicator (fun x => w x * pderiv j φ x) x := by
      refine integral_congr_ae ?_
      filter_upwards [hae_grad, ae_restrict_mem B5_measurable] with x hxg hxB
      rw [hxg j, hpd_ψ x hxB]
      by_cases hxQ : x ∈ boxEN A B
      · rw [Set.indicator_of_mem hxQ, if_pos hxQ]; dsimp [ψ, w]; rw [if_pos hxB]
        have hgp : g₁ x ≠ 0 := (hg₁_pos x hxB).ne'
        field_simp [hgp]; ring
      · rw [Set.indicator_of_notMem hxQ, if_neg hxQ, mul_zero, add_zero]
        have hφ0 : φ x = 0 := by by_contra hne; exact hxQ (hφ.2.2 (subset_tsupport φ hne))
        dsimp [ψ]; rw [if_pos hxB, hφ0, zero_div, mul_zero]
    rw [hcongr_B5, setIntegral_indicator (boxEN_measurable A B), Set.inter_eq_right.mpr hQ_sub] at hsum0
    exact hsum0
  -- Glue via connectedness of `B5 \ {0}`!
  let Uloc : ℝ → Set (EN 5) := fun c =>
    {x ∈ B5 \ {(0 : EN 5)} | ∃ r > 0, Metric.ball x r ⊆ B5 \ {(0 : EN 5)} ∧
      ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), w y = c}
  have hU_open : ∀ c : ℝ, IsOpen (Uloc c) := fun c => by
    rw [Metric.isOpen_iff]; rintro x ⟨_, r, hr, hsub, hae⟩
    refine ⟨r, hr, fun y hy => ⟨hsub hy, r - dist y x, sub_pos.mpr hy,
      (Metric.ball_subset_ball' (by linarith : r - dist y x + dist y x ≤ r)).trans hsub,
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball' (by linarith)) hae⟩⟩
  have hU_cov : ∀ x ∈ B5 \ {(0 : EN 5)}, ∃ c : ℝ, x ∈ Uloc c := by
    intro x hx
    have hopen : IsOpen (B5 \ {(0 : EN 5)}) := B5_isOpen.sdiff isClosed_singleton
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    let A : Fin 5 → ℝ := fun j => x j - R / 10
    let B : Fin 5 → ℝ := fun j => x j + R / 10
    have hAB : ∀ j, A j < B j := fun j => by dsimp [A, B]; linarith
    have hcl_sub : closure (boxEN A B) ⊆ B5 \ {(0 : EN 5)} := by
      have hcl_box : closure (boxEN A B) ⊆ {y : EN 5 | ∀ j : Fin 5, A j ≤ y j ∧ y j ≤ B j} := by
        refine closure_minimal (fun y hy j => ⟨(hy j).1.le, (hy j).2.le⟩) ?_
        have : {y : EN 5 | ∀ j : Fin 5, A j ≤ y j ∧ y j ≤ B j} =
            ⋂ j : Fin 5, {y : EN 5 | A j ≤ y j} ∩ {y : EN 5 | y j ≤ B j} := by ext y; simp
        rw [this]; exact isClosed_iInter fun j =>
          (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const)
      refine hcl_box.trans fun y hy => hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖y - x‖ ^ 2 < R ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ j : Fin 5, ‖(y - x) j‖ ^ 2 ≤ (R / 10) ^ 2 := fun j => by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          have h1a : x j - R / 10 ≤ y j := (hy j).1
          have h1b : y j ≤ x j + R / 10 := (hy j).2
          have h1 : |y j - x j| ≤ R / 10 := abs_le.mpr ⟨by linarith only [h1a], by linarith only [h1b]⟩
          simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) h1
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
        have hgap : R ^ 2 - 5 * (R / 10) ^ 2 = (19 / 20) * R ^ 2 := by ring
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        linarith only [hsum, hgap, hR2]
      exact lt_of_pow_lt_pow_left₀ 2 hR.le hsq
    obtain ⟨c, hc⟩ := hw_const_box A B hAB hcl_sub
    have hsmall_sub : Metric.ball x (R / 10) ⊆ boxEN A B := fun y hy j => by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h1 : |y j - x j| < R / 10 := lt_of_le_of_lt (by simpa [PiLp.sub_apply] using abs_coord_le_norm (y - x) j) hy
      rw [abs_lt] at h1; exact ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
    exact ⟨c, hx, R / 10, by linarith, hsmall_sub.trans (subset_closure.trans hcl_sub),
      ae_restrict_of_ae_restrict_of_subset hsmall_sub hc⟩
  have hU_disj : ∀ c₁ c₂ : ℝ, c₁ ≠ c₂ → Disjoint (Uloc c₁) (Uloc c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨_, r₁, hr₁, _, hae₁⟩ ⟨_, r₂, hr₂, _, hae₂⟩
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have h1 := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_left r₁ r₂)) hae₁
    have h2 := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_right r₁ r₂)) hae₂
    have h12 : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), c₁ = c₂ := by
      filter_upwards [h1, h2] with y hy1 hy2; exact hy1.symm.trans hy2
    have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
    have hnull : volume (Metric.ball x r) = 0 := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff] at h12
      refine measure_mono_null ?_ h12
      intro y hy h
      exact hne (h hy)
    exact hpos.ne' hnull
  let x₀ : EN 5 := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  have hx₀ : x₀ ∈ B5 \ {(0 : EN 5)} := ⟨by rw [B5, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num,
    fun h0 => by have hc := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 5); simp [x₀] at hc⟩
  obtain ⟨c₀, hx₀_c₀⟩ := hU_cov x₀ hx₀
  have hall_c₀ : B5 \ {(0 : EN 5)} ⊆ Uloc c₀ := by
    let V : Set (EN 5) := ⋃ (c : ℝ) (_ : c ≠ c₀), Uloc c
    have hV_open : IsOpen V := isOpen_iUnion fun c => isOpen_iUnion fun _ => hU_open c
    have hcov_UV : B5 \ {(0 : EN 5)} ⊆ Uloc c₀ ∪ V := fun x hx => by
      obtain ⟨c, hxc⟩ := hU_cov x hx
      by_cases hc : c = c₀
      · left; rwa [← hc]
      · right; exact Set.mem_iUnion₂.mpr ⟨c, hc, hxc⟩
    have hdisj_UV : (B5 \ {(0 : EN 5)} ∩ (Uloc c₀ ∩ V)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ hx1 hx2
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx2
      exact Set.disjoint_left.mp (hU_disj c₀ c (Ne.symm hc)) hx1 hxc
    have hV_empty : (B5 \ {(0 : EN 5)} ∩ V) = ∅ := by
      rcases isConnected_B5_punctured.isPreconnected (Uloc c₀) V (hU_open c₀) hV_open hcov_UV with h
      by_contra hne
      have hne1 : (B5 \ {(0 : EN 5)} ∩ Uloc c₀).Nonempty := ⟨x₀, hx₀, hx₀_c₀⟩
      have hne2 : (B5 \ {(0 : EN 5)} ∩ V).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨y, hy⟩ := h hne1 hne2
      rw [hdisj_UV] at hy; exact hy
    intro x hx
    rcases hcov_UV hx with h1 | h2
    · exact h1
    · exfalso; have : x ∈ B5 \ {(0 : EN 5)} ∩ V := ⟨hx, h2⟩; rw [hV_empty] at this; exact this
  -- Deduce `w =ᵐ[μB] c₀` by covering `B5 \ {0}` with countably many rational balls!
  have hw_ae_c₀ : ∀ᵐ x ∂μB, w x = c₀ := by
    let Qs : Set ((Fin 5 → ℚ) × ℚ) :=
      {qr | 0 < (qr.2 : ℝ) ∧ Metric.ball (WithLp.toLp 2 (fun j => (qr.1 j : ℝ))) (qr.2 : ℝ) ⊆ B5 \ {(0 : EN 5)} ∧
        ∀ᵐ y ∂(volume.restrict (Metric.ball (WithLp.toLp 2 (fun j => (qr.1 j : ℝ))) (qr.2 : ℝ))), w y = c₀}
    have hcov_Q : B5 \ {(0 : EN 5)} ⊆ ⋃ qr ∈ Qs, Metric.ball (WithLp.toLp 2 (fun j => (qr.1 j : ℝ))) (qr.2 : ℝ) := by
      intro x hx
      obtain ⟨_, r, hr, hsub, hae⟩ := hall_c₀ hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r / 4 < r / 3 by linarith)
      have hex_p : ∀ j : Fin 5, ∃ p : ℚ, x j - r / 10 < (p : ℝ) ∧ (p : ℝ) < x j + r / 10 := fun j =>
        exists_rat_btwn (by linarith)
      choose p hp1 hp2 using hex_p
      let xq : EN 5 := WithLp.toLp 2 (fun j => (p j : ℝ))
      have hdx : dist x xq < r / 4 := by
        rw [dist_eq_norm]
        have hsq : ‖x - xq‖ ^ 2 < (r / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin 5, ‖(x - xq) j‖ ^ 2 < (r / 10) ^ 2 := fun j => by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            have h1 : |x j - (p j : ℝ)| < r / 10 := abs_lt.mpr ⟨by linarith [hp2 j], by linarith [hp1 j]⟩
            simpa only [sq] using mul_self_lt_mul_self (abs_nonneg _) h1
          have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
            (fun j _ => hterm j)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
          have hgap : (r / 4) ^ 2 - 5 * (r / 10) ^ 2 = (1 / 80) * r ^ 2 := by ring
          have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
          linarith only [hsum, hgap, hr2]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hball_sub : Metric.ball xq (q : ℝ) ⊆ Metric.ball x r :=
        Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
      refine Set.mem_iUnion₂.mpr ⟨(p, q), ⟨by linarith, hball_sub.trans hsub,
        ae_restrict_of_ae_restrict_of_subset hball_sub hae⟩, ?_⟩
      rw [Metric.mem_ball]; linarith
    rw [ae_restrict_iff' B5_measurable, ae_iff]
    have hsub_null : {x : EN 5 | ¬(x ∈ B5 → w x = c₀)} ⊆ {(0 : EN 5)} ∪
        ⋃ qr ∈ Qs, {x ∈ Metric.ball (WithLp.toLp 2 (fun j => (qr.1 j : ℝ))) (qr.2 : ℝ) | w x ≠ c₀} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        obtain ⟨qr, hqr, hmem⟩ := Set.mem_iUnion₂.mp (hcov_Q ⟨hx.1, hx0⟩)
        exact Set.mem_iUnion₂.mpr ⟨qr, hqr, hmem, hx.2⟩
    refine measure_mono_null hsub_null (measure_union_null (measure_singleton _) ?_)
    rw [measure_biUnion_null_iff (Set.to_countable Qs)]
    intro qr hqr
    have h := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hqr.2.2
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro x hx hmem
    exact hx.2 (hmem hx.1)
  -- Therefore `u.val = (c₀ * ‖gL2 0‖) • ψRad 0`, contradicting `horth` and `hu`!
  have hu_eq : u.val = (c₀ * ‖gL2 0‖) • ψRad 0 := by
    apply Lp.ext
    filter_upwards [hw_ae_c₀, gL2_coeFn 0, Lp.coeFn_smul (c₀ * ‖gL2 0‖) (ψRad 0),
      Lp.coeFn_smul (‖gL2 0‖⁻¹) (gL2 0), ae_restrict_mem B5_measurable] with x hwx hg0 hsm1 hsm2 hxB
    rw [hsm1, Pi.smul_apply, smul_eq_mul]
    have hψx : (ψRad 0 : EN 5 → ℝ) x = ‖gL2 0‖⁻¹ * g₁ x := by
      change ((‖gL2 0‖⁻¹ • gL2 0 : L2B) : EN 5 → ℝ) x = _
      rw [hsm2, Pi.smul_apply, smul_eq_mul, hg0]
    rw [hψx]
    have hgp : g₁ x ≠ 0 := (hg₁_pos x hxB).ne'
    have hux : (u.val : EN 5 → ℝ) x = c₀ * g₁ x := (div_eq_iff hgp).mp hwx
    rw [hux]
    have hgn : ‖gL2 0‖ ≠ 0 := (gL2_norm_pos 0).ne'
    field_simp [hgn]
  have hc0 : c₀ * ‖gL2 0‖ = 0 := by
    rw [hu_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, ψRad_norm, one_pow, mul_one] at horth
    exact horth
  rw [hc0, zero_smul] at hu_eq
  exact hu hu_eq

/-! ## Part 4: Constructing a Complete Dirichlet Eigensystem `(lam, ω)` Containing Every `ψRad k` -/

/-- Closed span `W` of all explicit radial eigenfunctions `{ψRad k}`, and its orthogonal complement `M = Wᗮ`. -/
private noncomputable def Wrad : Submodule ℝ L2B :=
  (Submodule.span ℝ (Set.range ψRad)).topologicalClosure

private noncomputable def Morth : Submodule ℝ L2B := Wradᗮ

private lemma Morth_isClosed : IsClosed (Morth : Set L2B) := Submodule.isClosed_orthogonal _

private lemma Morth_invariant (u : L2B) (hu : u ∈ Morth) : resolventR u ∈ Morth := by
  change resolventR u ∈ Wradᗮ
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hRw : resolventR w ∈ Wrad := by
    have hw_cl : w ∈ closure (Submodule.span ℝ (Set.range ψRad) : Set L2B) := hw
    have hmaps : Set.MapsTo resolventR (Submodule.span ℝ (Set.range ψRad) : Set L2B) Wrad := by
      intro x hx
      refine subset_closure ?_
      change resolventR x ∈ Submodule.span ℝ (Set.range ψRad)
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨k, rfl⟩
        rw [resolventR_ψRad k]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
    have hsub : resolventR '' closure (Submodule.span ℝ (Set.range ψRad) : Set L2B) ⊆ (Wrad : Set L2B) :=
      (image_closure_subset_closure_image resolventR.continuous).trans
        (closure_minimal hmaps.image_subset isClosed_closure)
    exact hsub ⟨w, hw_cl, rfl⟩
  rw [← resolventR_selfAdjoint]
  exact (Submodule.mem_orthogonal _ _).mp hu _ hRw

/-- Measure-preserving reflection of the `0`-th coordinate on `EN 5`. -/
private noncomputable def refl0 : EN 5 ≃ᵐ EN 5 :=
  (split5 0).trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl (Fin 4 → ℝ))).trans (split5 0).symm)

private lemma mp_refl0 : MeasurePreserving refl0 volume volume := by
  have hneg : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  exact (mp_split5 0).symm.comp ((hneg.prod (MeasurePreserving.id volume)).comp (mp_split5 0))

private lemma refl0_coord (x : EN 5) (j : Fin 5) :
    (refl0 x) j = if j = 0 then -(x 0) else x j := by
  have hval : refl0 x = (split5 0).symm (-(split5 0 x).1, (split5 0 x).2) := rfl
  rw [hval, split5_symm_apply]
  change (Fin.insertNth (α := fun _ => ℝ) (0 : Fin 5) (-(split5 0 x).1) (split5 0 x).2) j = _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [split5, toPi5]
  · simp [split5, toPi5, Fin.succ_ne_zero]; rfl

private lemma refl0_norm (x : EN 5) : ‖refl0 x‖ = ‖x‖ := by
  have hsq : ‖refl0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [refl0_coord x j]; split_ifs with h <;> simp [h]
  nlinarith [norm_nonneg (refl0 x), norm_nonneg x]

private lemma refl0_preimage_B5 : refl0 ⁻¹' B5 = B5 := by
  ext x; simp only [Set.mem_preimage, B5, Metric.mem_ball, dist_zero_right, refl0_norm]

/-- Disjoint odd shell functions `oddShell m ∈ Morth` proving `Morth` is infinite-dimensional! -/
private noncomputable def oddShellFun (m : ℕ) (x : EN 5) : ℝ :=
  ({y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m}).indicator (fun y => y 0) x

private lemma oddShellFun_memLp (m : ℕ) : MemLp (oddShellFun m) 2 μB := by
  have hmeas : MeasurableSet {y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  refine MemLp.of_bound ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.aestronglyMeasurable.indicator hmeas)
    1 ((ae_restrict_iff' B5_measurable).mpr (ae_of_all _ fun x hx => ?_))
  unfold oddShellFun
  by_cases h : x ∈ {y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m}
  · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
    exact (abs_coord_le_norm x 0).trans (show ‖x‖ < 1 by simpa [B5, Metric.mem_ball, dist_zero_right] using hx).le
  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one

private noncomputable def oddShell (m : ℕ) : L2B := (oddShellFun_memLp m).toLp (oddShellFun m)

private lemma oddShell_coeFn (m : ℕ) : (oddShell m : EN 5 → ℝ) =ᵐ[μB] oddShellFun m :=
  (oddShellFun_memLp m).coeFn_toLp

private lemma oddShell_mem_Morth (m : ℕ) : oddShell m ∈ Morth := by
  change oddShell m ∈ Wradᗮ
  rw [Submodule.mem_orthogonal]
  intro w hw
  have h_orth_ψ : ∀ k : ℕ, @inner ℝ L2B _ (ψRad k) (oddShell m) = 0 := by
    intro k
    unfold ψRad; rw [real_inner_smul_left]
    suffices h : @inner ℝ L2B _ (gL2 k) (oddShell m) = 0 by rw [h, mul_zero]
    rw [L2.inner_def]
    have hae : (fun x => @inner ℝ ℝ _ ((gL2 k : EN 5 → ℝ) x) ((oddShell m : EN 5 → ℝ) x)) =ᵐ[μB]
        fun x => gFun (muRoot k) x * oddShellFun m x := by
      filter_upwards [gL2_coeFn k, oddShell_coeFn m] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    rw [integral_congr_ae hae]
    have hodd : ∀ x : EN 5, gFun (muRoot k) (refl0 x) * oddShellFun m (refl0 x) =
        -(gFun (muRoot k) x * oddShellFun m x) := fun x => by
      have hg : gFun (muRoot k) (refl0 x) = gFun (muRoot k) x := by
        unfold gFun
        by_cases hx0 : x = 0
        · subst hx0
          have hr0 : refl0 0 = 0 := norm_eq_zero.mp (by rw [refl0_norm, norm_zero])
          rw [if_pos rfl, if_pos hr0]
        · have hrne : refl0 x ≠ 0 := fun h0 => hx0 (norm_eq_zero.mp (by rw [← refl0_norm x, h0, norm_zero]))
          rw [if_neg hx0, if_neg hrne, refl0_norm]
      have ho : oddShellFun m (refl0 x) = -oddShellFun m x := by
        unfold oddShellFun
        by_cases hmem : 1 / (2 : ℝ) ^ (m + 1) < ‖x‖ ∧ ‖x‖ < 1 / (2 : ℝ) ^ m
        · have hm' : refl0 x ∈ {y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m} := by
            simpa [refl0_norm] using hmem
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem (show x ∈ _ from hmem), refl0_coord x 0, if_pos rfl]
        · have hm' : refl0 x ∉ {y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m} := by
            simpa [refl0_norm] using hmem
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem (show x ∉ _ from hmem), neg_zero]
      rw [hg, ho]; ring
    have hcomp := mp_refl0.setIntegral_preimage_emb refl0.measurableEmbedding
      (fun x => gFun (muRoot k) x * oddShellFun m x) B5
    rw [refl0_preimage_B5] at hcomp
    have hneg : ∫ x in B5, gFun (muRoot k) x * oddShellFun m x =
        - ∫ x in B5, gFun (muRoot k) x * oddShellFun m x := by
      conv_lhs => rw [← hcomp]
      simp_rw [hodd]; rw [integral_neg]
    linarith
  have h_orth_span : ∀ x ∈ Submodule.span ℝ (Set.range ψRad), @inner ℝ L2B _ x (oddShell m) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨k, rfl⟩; exact h_orth_ψ k
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [real_inner_smul_left, ih, mul_zero]
  have hcl : w ∈ closure {x : L2B | @inner ℝ L2B _ x (oddShell m) = 0} :=
    closure_mono (fun x hx => h_orth_span x hx) hw
  have hclosed : IsClosed {x : L2B | @inner ℝ L2B _ x (oddShell m) = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  rw [hclosed.closure_eq] at hcl
  exact hcl

private lemma oddShell_ne_zero (m : ℕ) : oddShell m ≠ 0 := by
  let r : ℝ := 1 / (2 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  let A : Fin 5 → ℝ := fun j => if j = 0 then (3 / 4) * r else -(1 / 16) * r
  let B : Fin 5 → ℝ := fun j => if j = 0 then (7 / 8) * r else (1 / 16) * r
  have hAB : ∀ j : Fin 5, A j < B j := fun j => by
    dsimp [A, B]; split_ifs <;> linarith
  have hQ_sub : boxEN A B ⊆ B5 ∩ {y : EN 5 | 1 / (2 : ℝ) ^ (m + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m} := by
    intro x hx
    have h0 := hx 0; dsimp [A, B] at h0
    have hlo : (1 / (2 : ℝ) ^ (m + 1)) ^ 2 < ‖x‖ ^ 2 := by
      have h1 : (3 / 4 * r) ^ 2 < (x 0) ^ 2 := by nlinarith [h0.1]
      have h2 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x 0)]; exact sq_le_sq' (by linarith [abs_nonneg (x 0), norm_nonneg x]) (abs_coord_le_norm x 0)
      have hpow : 1 / (2 : ℝ) ^ (m + 1) = r / 2 := by dsimp [r]; rw [pow_succ]; ring
      rw [hpow]; nlinarith
    have hhi : ‖x‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin 5, ‖x j‖ ^ 2 < if j = 0 then (7 / 8 * r) ^ 2 else (1 / 16 * r) ^ 2 := fun j => by
        rw [Real.norm_eq_abs, sq_abs]
        have hj := hx j; dsimp [A, B] at hj
        split_ifs with h
        · rw [if_pos h, if_pos h] at hj; nlinarith [hj.1, hj.2]
        · rw [if_neg h, if_neg h] at hj; nlinarith [hj.1, hj.2]
      have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
        (fun j _ => hterm j)
      simp only [Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hsum
      rw [Fin.sum_univ_five]
      nlinarith
    have hnorm_lo : 1 / (2 : ℝ) ^ (m + 1) < ‖x‖ := by nlinarith [norm_nonneg x, show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity]
    have hnorm_hi : ‖x‖ < r := by nlinarith [norm_nonneg x]
    exact ⟨by simp only [B5, Metric.mem_ball, dist_zero_right]; linarith, hnorm_lo, hnorm_hi⟩
  have hQ_pos : 0 < volume (boxEN A B) := by
    have hpre := boxEN_preimage A B
    rw [← hpre, mp_toPi5.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
    change 0 < (Measure.pi fun _ : Fin 5 => (volume : Measure ℝ)) _
    rw [Measure.pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hAB j))).ne'
  intro h0
  have hae : (fun x => oddShellFun m x) =ᵐ[μB] fun _ => (0 : ℝ) :=
    (oddShell_coeFn m).symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 μB)
  rw [Filter.EventuallyEq, ae_restrict_iff' B5_measurable, ae_iff] at hae
  have hsub : boxEN A B ⊆ {x : EN 5 | ¬(x ∈ B5 → oddShellFun m x = 0)} := by
    intro x hx h
    have hxB := (hQ_sub hx).1
    have hxS := (hQ_sub hx).2
    have hval := h hxB
    unfold oddShellFun at hval
    rw [Set.indicator_of_mem hxS] at hval
    have hx0 := (hx 0).1; dsimp [A] at hx0
    linarith
  exact hQ_pos.ne' (measure_mono_null hsub hae)

private lemma oddShell_orthogonal {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    @inner ℝ L2B _ (oddShell m₁) (oddShell m₂) = 0 := by
  rw [L2.inner_def]
  have hae : (fun x => @inner ℝ ℝ _ ((oddShell m₁ : EN 5 → ℝ) x) ((oddShell m₂ : EN 5 → ℝ) x)) =ᵐ[μB]
      fun _ => (0 : ℝ) := by
    filter_upwards [oddShell_coeFn m₁, oddShell_coeFn m₂] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
    rw [mul_comm]
    unfold oddShellFun
    by_cases hm1 : 1 / (2 : ℝ) ^ (m₁ + 1) < ‖x‖ ∧ ‖x‖ < 1 / (2 : ℝ) ^ m₁
    · by_cases hm2 : 1 / (2 : ℝ) ^ (m₂ + 1) < ‖x‖ ∧ ‖x‖ < 1 / (2 : ℝ) ^ m₂
      · exfalso
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : m₁ + 1 ≤ m₂ := hlt
          have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hle
          have hdiv : 1 / (2 : ℝ) ^ m₂ ≤ 1 / (2 : ℝ) ^ (m₁ + 1) := one_div_le_one_div_of_le (by positivity) hpow
          linarith [hm1.1, hm2.2]
        · have hle : m₂ + 1 ≤ m₁ := hgt
          have hpow : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ (by norm_num) hle
          have hdiv : 1 / (2 : ℝ) ^ m₁ ≤ 1 / (2 : ℝ) ^ (m₂ + 1) := one_div_le_one_div_of_le (by positivity) hpow
          linarith [hm2.1, hm1.2]
      · rw [Set.indicator_of_notMem (show x ∉ {y : EN 5 | 1 / (2 : ℝ) ^ (m₂ + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m₂} from hm2), mul_zero]
    · rw [Set.indicator_of_notMem (show x ∉ {y : EN 5 | 1 / (2 : ℝ) ^ (m₁ + 1) < ‖y‖ ∧ ‖y‖ < 1 / (2 : ℝ) ^ m₁} from hm1), zero_mul]
  rw [integral_congr_ae hae, integral_zero]

private lemma Morth_inf_dim (k : ℕ) :
    ∃ f : Fin (k + 1) → L2B, (∀ m, f m ∈ Morth) ∧ LinearIndependent ℝ f := by
  refine ⟨fun m => oddShell m.1, fun m => oddShell_mem_Morth m.1, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hip := congrArg (fun v => @inner ℝ L2B _ (oddShell i.1) v) hc
  rw [inner_zero_right, inner_sum] at hip
  simp_rw [real_inner_smul_right] at hip
  rw [Finset.sum_eq_single i] at hip
  · rw [real_inner_self_eq_norm_sq] at hip
    exact (mul_eq_zero.mp hip).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr (oddShell_ne_zero i.1))).ne'
  · intro j _ hji
    rw [oddShell_orthogonal (fun h => hji (Fin.ext h).symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- 2-pointer merge of two antitone positive sequences `α` and `ν` tending to `0`, with `ν 0 < α 0`. -/
private noncomputable def mergeState (α ν : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    if ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1
    then ((mergeState α ν m).1 + 1, (mergeState α ν m).2)
    else ((mergeState α ν m).1, (mergeState α ν m).2 + 1)

private lemma mergeState_succ (α ν : ℕ → ℝ) (m : ℕ) :
    mergeState α ν (m + 1) =
      if ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1
      then ((mergeState α ν m).1 + 1, (mergeState α ν m).2)
      else ((mergeState α ν m).1, (mergeState α ν m).2 + 1) := rfl

private noncomputable def mergePick (α ν : ℕ → ℝ) (m : ℕ) : ℕ ⊕ ℕ :=
  if ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1
  then Sum.inl (mergeState α ν m).1
  else Sum.inr (mergeState α ν m).2

private lemma mergeState_sum (α ν : ℕ → ℝ) (m : ℕ) :
    (mergeState α ν m).1 + (mergeState α ν m).2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mergeState_succ]; split_ifs <;> dsimp <;> omega

private lemma mergeState_mono_fst (α ν : ℕ → ℝ) : Monotone (fun m => (mergeState α ν m).1) :=
  monotone_nat_of_le_succ fun m => by rw [mergeState_succ]; split_ifs <;> dsimp <;> omega

private lemma mergeState_mono_snd (α ν : ℕ → ℝ) : Monotone (fun m => (mergeState α ν m).2) :=
  monotone_nat_of_le_succ fun m => by rw [mergeState_succ]; split_ifs <;> dsimp <;> omega

private lemma mergePick_injective (α ν : ℕ → ℝ) : Function.Injective (mergePick α ν) := by
  intro m₁ m₂ h
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
  · exact (this h.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : m₁ + 1 ≤ m₂ := Nat.lt_of_le_of_ne hle hne
  unfold mergePick at h
  by_cases h1 : ν (mergeState α ν m₁).2 ≤ α (mergeState α ν m₁).1 <;>
    by_cases h2 : ν (mergeState α ν m₂).2 ≤ α (mergeState α ν m₂).1
  · rw [if_pos h1, if_pos h2] at h
    have hfst_step : (mergeState α ν (m₁ + 1)).1 = (mergeState α ν m₁).1 + 1 := by
      rw [mergeState_succ, if_pos h1]
    have hge : (mergeState α ν m₁).1 + 1 ≤ (mergeState α ν m₂).1 :=
      hfst_step ▸ mergeState_mono_fst α ν hlt
    have heq := Sum.inl.inj h
    omega
  · rw [if_pos h1, if_neg h2] at h; cases h
  · rw [if_neg h1, if_pos h2] at h; cases h
  · rw [if_neg h1, if_neg h2] at h
    have hsnd_step : (mergeState α ν (m₁ + 1)).2 = (mergeState α ν m₁).2 + 1 := by
      rw [mergeState_succ, if_neg h1]
    have hge : (mergeState α ν m₁).2 + 1 ≤ (mergeState α ν m₂).2 :=
      hsnd_step ▸ mergeState_mono_snd α ν hlt
    have heq := Sum.inr.inj h
    omega

private lemma mergePick_surjective {α ν : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hν_pos : ∀ k, 0 < ν k)
    (hα_zero : Tendsto α atTop (𝓝 0)) (hν_zero : Tendsto ν atTop (𝓝 0)) :
    Function.Surjective (mergePick α ν) := by
  -- First show both coordinates are unbounded!
  have hfst_unbdd : ∀ k : ℕ, ∃ m : ℕ, k < (mergeState α ν m).1 := by
    intro k
    by_contra hall; push Not at hall
    have hle_all : ∀ m : ℕ, (mergeState α ν m).1 ≤ k := hall
    have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    let a_min : ℝ := (Finset.range (k + 1)).inf' hne α
    have hamin_pos : 0 < a_min := by
      dsimp [a_min]; rw [Finset.lt_inf'_iff]; intro i _; exact hα_pos i
    obtain ⟨J', hJ'⟩ := (Metric.tendsto_atTop.mp hν_zero) a_min hamin_pos
    let M := k + J' + 1
    have hM_fst : (mergeState α ν M).1 ≤ k := hle_all M
    have hM_snd : J' ≤ (mergeState α ν M).2 := by have := mergeState_sum α ν M; omega
    have hind : ∀ d : ℕ, (mergeState α ν (M + d)).1 ≤ k →
        (mergeState α ν (M + d)).1 = (mergeState α ν M).1 + d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle'
        have hprev : (mergeState α ν (M + d)).1 ≤ k := (mergeState_mono_fst α ν (Nat.le_succ _)).trans hle'
        have hsnd' : J' ≤ (mergeState α ν (M + d)).2 :=
          hM_snd.trans (mergeState_mono_snd α ν (Nat.le_add_right M d))
        have hν_lt' : ν (mergeState α ν (M + d)).2 < a_min := by
          have hd := hJ' _ hsnd'; rw [Real.dist_eq, sub_zero, abs_of_pos (hν_pos _)] at hd; exact hd
        have hamin_le' : a_min ≤ α (mergeState α ν (M + d)).1 :=
          Finset.inf'_le α (Finset.mem_range.mpr (by omega))
        have hst : (mergeState α ν (M + d + 1)).1 = (mergeState α ν (M + d)).1 + 1 := by
          rw [mergeState_succ, if_pos (lt_of_lt_of_le hν_lt' hamin_le').le]
        rw [show M + (d + 1) = M + d + 1 from rfl, hst, ih hprev]; omega
    have hboom := hind (k + 1) (hle_all (M + (k + 1)))
    have hle_end := hle_all (M + (k + 1))
    omega
  have hsnd_unbdd : ∀ k : ℕ, ∃ m : ℕ, k < (mergeState α ν m).2 := by
    intro k
    have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    let v_min : ℝ := (Finset.range (k + 1)).inf' hne ν
    have hvmin_pos : 0 < v_min := by
      dsimp [v_min]; rw [Finset.lt_inf'_iff]; intro i _; exact hν_pos i
    obtain ⟨I', hI'⟩ := (Metric.tendsto_atTop.mp hα_zero) v_min hvmin_pos
    by_contra hall; push Not at hall
    let M := I' + k + 1
    have hM_snd : (mergeState α ν M).2 ≤ k := hall M
    have hM_fst : I' ≤ (mergeState α ν M).1 := by have := mergeState_sum α ν M; omega
    have hind : ∀ d : ℕ, (mergeState α ν (M + d)).2 ≤ k →
        (mergeState α ν (M + d)).2 = (mergeState α ν M).2 + d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle'
        have hprev : (mergeState α ν (M + d)).2 ≤ k := (mergeState_mono_snd α ν (Nat.le_succ _)).trans hle'
        have hfst' : I' ≤ (mergeState α ν (M + d)).1 :=
          hM_fst.trans (mergeState_mono_fst α ν (Nat.le_add_right M d))
        have hα_lt' : α (mergeState α ν (M + d)).1 < v_min := by
          have hd := hI' _ hfst'; rw [Real.dist_eq, sub_zero, abs_of_pos (hα_pos _)] at hd; exact hd
        have hvmin_le' : v_min ≤ ν (mergeState α ν (M + d)).2 :=
          Finset.inf'_le ν (Finset.mem_range.mpr (by omega))
        have hst : (mergeState α ν (M + d + 1)).2 = (mergeState α ν (M + d)).2 + 1 := by
          rw [mergeState_succ, if_neg (not_le.mpr (lt_of_lt_of_le hα_lt' hvmin_le'))]
        rw [show M + (d + 1) = M + d + 1 from rfl, hst, ih hprev]; omega
    have hboom := hind (k + 1) (hall (M + (k + 1)))
    have hle_end := hall (M + (k + 1))
    omega
  -- Now take the least `m` where `(mergeState α ν m).1` (or `.2`) exceeds `k`!
  rintro (k | k)
  · classical
    let m₁ := Nat.find (hfst_unbdd k)
    have hm₁_gt : k < (mergeState α ν m₁).1 := Nat.find_spec (hfst_unbdd k)
    have hm₁_pos : 0 < m₁ := by
      by_contra h0; have : m₁ = 0 := by omega
      rw [this] at hm₁_gt; simp [mergeState] at hm₁_gt
    let m := m₁ - 1
    have hm_succ : m + 1 = m₁ := by omega
    have hm_le : (mergeState α ν m).1 ≤ k := not_lt.mp (Nat.find_min (hfst_unbdd k) (by omega))
    have hstep : (mergeState α ν (m + 1)).1 = (mergeState α ν m).1 + 1 ∧ ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1 := by
      rw [← hm_succ] at hm₁_gt
      rw [mergeState_succ] at hm₁_gt ⊢
      by_cases hcond : ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1
      · rw [if_pos hcond]; exact ⟨rfl, hcond⟩
      · rw [if_neg hcond] at hm₁_gt; dsimp at hm₁_gt; omega
    have hfst_eq : (mergeState α ν m).1 = k := by rw [← hm_succ] at hm₁_gt; omega
    refine ⟨m, ?_⟩
    unfold mergePick; rw [if_pos hstep.2, hfst_eq]
  · classical
    let m₁ := Nat.find (hsnd_unbdd k)
    have hm₁_gt : k < (mergeState α ν m₁).2 := Nat.find_spec (hsnd_unbdd k)
    have hm₁_pos : 0 < m₁ := by
      by_contra h0; have : m₁ = 0 := by omega
      rw [this] at hm₁_gt; simp [mergeState] at hm₁_gt
    let m := m₁ - 1
    have hm_succ : m + 1 = m₁ := by omega
    have hm_le : (mergeState α ν m).2 ≤ k := not_lt.mp (Nat.find_min (hsnd_unbdd k) (by omega))
    have hstep : (mergeState α ν (m + 1)).2 = (mergeState α ν m).2 + 1 ∧ ¬ (ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1) := by
      rw [← hm_succ] at hm₁_gt
      rw [mergeState_succ] at hm₁_gt ⊢
      by_cases hcond : ν (mergeState α ν m).2 ≤ α (mergeState α ν m).1
      · rw [if_pos hcond] at hm₁_gt; dsimp at hm₁_gt; omega
      · rw [if_neg hcond]; exact ⟨rfl, hcond⟩
    have hsnd_eq : (mergeState α ν m).2 = k := by rw [← hm_succ] at hm₁_gt; omega
    refine ⟨m, ?_⟩
    unfold mergePick; rw [if_neg hstep.2, hsnd_eq]

private lemma mergeVal_antitone {α ν : ℕ → ℝ} (hα : Antitone α) (hν : Antitone ν) :
    Antitone (fun m => Sum.elim α ν (mergePick α ν m)) := by
  refine antitone_nat_of_succ_le fun m => ?_
  have hval : ∀ k : ℕ, Sum.elim α ν (mergePick α ν k) = max (α (mergeState α ν k).1) (ν (mergeState α ν k).2) := fun k => by
    unfold mergePick; split_ifs with h
    · simp [max_eq_left h]
    · simp [max_eq_right (le_of_not_ge h)]
  rw [hval (m + 1), hval m]
  exact max_le_max (hα (mergeState_mono_fst α ν (Nat.le_succ m))) (hν (mergeState_mono_snd α ν (Nat.le_succ m)))

/-- Existence of a complete Dirichlet eigensystem `(lam, ω)` on `B5` containing EVERY explicit
radial eigenfunction `ψRad k`! -/
lemma exists_dirichletEigensystem_B5 :
    ∃ (lam : ℕ → ℝ) (ω : HilbertBasis ℕ ℝ L2B),
      IsDirichletEigensystem B5 lam ω ∧ ∀ k : ℕ, ∃ j : ℕ, ω j = ψRad k := by
  obtain ⟨β, ν, hβ_M, hβ_ortho, hν_bd, hν_anti, hν_zero, hβ_eig, hβ_comp⟩ :=
    spectral_theorem_subspace_real resolventR resolventR_selfAdjoint (fun _ h => resolventR_pos h)
      resolventR_norm_le resolventR_totallyBounded Morth_isClosed Morth_invariant Morth_inf_dim
  have hβ_H01 : ∀ n : ℕ, InH01 B5 (β n) := fun n => by
    have h := resolventR_mem_inH01 (β n)
    rw [hβ_eig n] at h
    have hsm := inH01_smul (ν n)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (hν_bd n).1.ne', one_smul] at hsm
  have hβ_weak : ∀ (n : ℕ) (v : L2B), InH01 B5 v →
      dirichletInner B5 (β n) v = ((ν n)⁻¹ - 1) * @inner ℝ L2B _ (β n) v := fun n v hv => by
    have hR : resolventH01 (β n) = ν n • H01B.mk (β n) (hβ_H01 n) := by
      apply Subtype.ext; apply WithLp.ofLp_injective; apply Prod.ext
      · exact hβ_eig n
      · apply WithLp.ofLp_injective
        rw [H01B.grad_eq (resolventH01 (β n)), H01B.grad_eq (ν n • H01B.mk (β n) (hβ_H01 n))]
        change weakGrad B5 (resolventR (β n)) = weakGrad B5 (ν n • β n)
        rw [hβ_eig n]
    have hspec := resolventH01_spec (β n) (H01B.mk v hv)
    rw [hR, real_inner_smul_left (F := H01B), H01B.inner_eq, H01B.mk_val, H01B.mk_val] at hspec
    have hpos := (hν_bd n).1
    have h1 : @inner ℝ L2B _ (β n) v + dirichletInner B5 (β n) v = (ν n)⁻¹ * @inner ℝ L2B _ (β n) v := by
      field_simp [hpos.ne']; linarith
    linarith
  have hν_lt_α0 : ∀ n : ℕ, ν n < αRad 0 := fun n => by
    have horth0 : @inner ℝ L2B _ (ψRad 0) (β n) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (hβ_M n) (ψRad 0) (subset_closure (Submodule.subset_span ⟨0, rfl⟩))
    have hne : β n ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ_ortho.1 n]; exact one_ne_zero)
    have hstrict := ground_state_strict_ineq (H01B.mk (β n) (hβ_H01 n)) hne horth0
    rw [H01B.mk_val, hβ_weak n (β n) (hβ_H01 n), real_inner_self_eq_norm_sq, hβ_ortho.1 n, one_pow, mul_one, mul_one] at hstrict
    unfold αRad
    have hpos := (hν_bd n).1
    have h1 : 1 + (muRoot 0) ^ 2 < (ν n)⁻¹ := by linarith
    have h2 := inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + (muRoot 0) ^ 2) h1
    simpa [inv_inv] using h2
  -- Merge `(αRad, ψRad)` and `(ν, β)`!
  let pick := mergePick αRad ν
  let γ : ℕ → ℝ := fun m => Sum.elim αRad ν (pick m)
  let ωRaw : ℕ → L2B := fun m => Sum.elim ψRad β (pick m)
  have hpick_inj : Function.Injective pick := mergePick_injective αRad ν
  have hpick_surj : Function.Surjective pick :=
    mergePick_surjective αRad_pos (fun n => (hν_bd n).1) αRad_tendsto_zero hν_zero
  have hγ_pos : ∀ m : ℕ, 0 < γ m := fun m => by
    dsimp [γ]; cases pick m with
    | inl k => exact αRad_pos k
    | inr n => exact (hν_bd n).1
  have hγ_lt1 : ∀ m : ℕ, γ m < 1 := fun m => by
    dsimp [γ]; cases pick m with
    | inl k => exact αRad_lt_one k
    | inr n => exact (hν_lt_α0 n).trans (αRad_lt_one 0)
  have hγ_anti : Antitone γ := mergeVal_antitone αRad_strictAnti.antitone hν_anti
  have hγ_0 : γ 0 = αRad 0 := by
    dsimp [γ, pick, mergePick]; simp [mergeState, (hν_lt_α0 0).le]
  have hγ_1_lt : γ 1 < γ 0 := by
    rw [hγ_0]
    have hst1 : mergeState αRad ν 1 = (1, 0) := by
      rw [mergeState_succ]; simp [mergeState, (hν_lt_α0 0).le]
    dsimp [γ, pick, mergePick]; rw [hst1]
    split_ifs
    · exact αRad_strictAnti Nat.zero_lt_one
    · exact hν_lt_α0 0
  have hγ_zero : Tendsto γ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨I, hI⟩ := (Metric.tendsto_atTop.mp αRad_tendsto_zero) ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hν_zero) ε hε
    choose preL hpreL using fun i : ℕ => hpick_surj (Sum.inl i)
    choose preR hpreR using fun j : ℕ => hpick_surj (Sum.inr j)
    let N₀ : ℕ := ((Finset.range I).sup preL) + ((Finset.range J).sup preR) + 1
    refine ⟨N₀, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos m)]
    have hval : γ m = max (αRad (mergeState αRad ν m).1) (ν (mergeState αRad ν m).2) := by
      dsimp [γ, pick, mergePick]; split_ifs with h
      · simp [max_eq_left h]
      · simp [max_eq_right (le_of_not_ge h)]
    rw [hval]
    have hfst_ge : I ≤ (mergeState αRad ν m).1 := by
      by_contra hlt; push Not at hlt
      let i := (mergeState αRad ν m).1
      have hiI : i < I := hlt
      have hm_lt : preL i < m := by
        have hle1 : preL i ≤ (Finset.range I).sup preL := Finset.le_sup (Finset.mem_range.mpr hiI)
        dsimp [N₀] at hm; omega
      have hst_p : (mergeState αRad ν (preL i + 1)).1 = i + 1 := by
        have hp := hpreL i
        dsimp [pick, mergePick] at hp
        by_cases hcond : ν (mergeState αRad ν (preL i)).2 ≤ αRad (mergeState αRad ν (preL i)).1
        · rw [if_pos hcond] at hp
          have heq := Sum.inl.inj hp
          rw [mergeState_succ, if_pos hcond]; simp [heq]
        · rw [if_neg hcond] at hp; cases hp
      have hge1 : i + 1 ≤ (mergeState αRad ν m).1 := hst_p ▸ mergeState_mono_fst αRad ν hm_lt
      omega
    have hsnd_ge : J ≤ (mergeState αRad ν m).2 := by
      by_contra hlt; push Not at hlt
      let j := (mergeState αRad ν m).2
      have hjJ : j < J := hlt
      have hm_lt : preR j < m := by
        have hle1 : preR j ≤ (Finset.range J).sup preR :=
          Finset.le_sup (Finset.mem_range.mpr hjJ)
        dsimp [N₀] at hm; omega
      have hst_p : (mergeState αRad ν (preR j + 1)).2 = j + 1 := by
        have hp := hpreR j
        dsimp [pick, mergePick] at hp
        by_cases hcond : ν (mergeState αRad ν (preR j)).2 ≤ αRad (mergeState αRad ν (preR j)).1
        · rw [if_pos hcond] at hp; cases hp
        · rw [if_neg hcond] at hp
          have heq := Sum.inr.inj hp
          rw [mergeState_succ, if_neg hcond]; simp [heq]
      have hge1 : j + 1 ≤ (mergeState αRad ν m).2 :=
        hst_p ▸ mergeState_mono_snd αRad ν hm_lt
      omega
    have h1 := hI _ hfst_ge; rw [Real.dist_eq, sub_zero, abs_of_pos (αRad_pos _)] at h1
    have h2 := hJ _ hsnd_ge; rw [Real.dist_eq, sub_zero, abs_of_pos (hν_bd _).1] at h2
    exact max_lt h1 h2
  have hω_ortho : Orthonormal ℝ ωRaw := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    dsimp [ωRaw]
    cases hp1 : pick m₁ with
    | inl k₁ =>
      cases hp2 : pick m₂ with
      | inl k₂ =>
        simp only [Sum.elim_inl]
        rw [orthonormal_iff_ite.mp ψRad_orthonormal k₁ k₂]
        have hiff : k₁ = k₂ ↔ m₁ = m₂ := ⟨fun h => hpick_inj (by rw [hp1, hp2, h]), fun h => by rw [h] at hp1; exact Sum.inl.inj (hp1.symm.trans hp2)⟩
        rw [if_congr hiff rfl rfl]
      | inr n₂ =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hne : m₁ ≠ m₂ := fun h => by rw [h] at hp1; rw [hp1] at hp2; cases hp2
        rw [if_neg hne]
        exact (Submodule.mem_orthogonal _ _).mp (hβ_M n₂) (ψRad k₁) (subset_closure (Submodule.subset_span ⟨k₁, rfl⟩))
    | inr n₁ =>
      cases hp2 : pick m₂ with
      | inl k₂ =>
        simp only [Sum.elim_inr, Sum.elim_inl]
        have hne : m₁ ≠ m₂ := fun h => by rw [h] at hp1; rw [hp1] at hp2; cases hp2
        rw [if_neg hne, real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (hβ_M n₁) (ψRad k₂) (subset_closure (Submodule.subset_span ⟨k₂, rfl⟩))
      | inr n₂ =>
        simp only [Sum.elim_inr]
        rw [orthonormal_iff_ite.mp hβ_ortho n₁ n₂]
        have hiff : n₁ = n₂ ↔ m₁ = m₂ := ⟨fun h => hpick_inj (by rw [hp1, hp2, h]), fun h => by rw [h] at hp1; exact Sum.inr.inj (hp1.symm.trans hp2)⟩
        rw [if_congr hiff rfl rfl]
  have hω_bot : (Submodule.span ℝ (Set.range ωRaw))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_m : ∀ m : ℕ, @inner ℝ L2B _ (ωRaw m) w = 0 := fun m =>
      (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨m, rfl⟩)
    have hw_M : w ∈ Morth := by
      change w ∈ Wradᗮ; rw [Submodule.mem_orthogonal]
      intro x hx
      have h_span : ∀ y ∈ Submodule.span ℝ (Set.range ψRad), @inner ℝ L2B _ y w = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨k, rfl⟩
          obtain ⟨m, hm⟩ := hpick_surj (Sum.inl k)
          have := hw_m m; dsimp [ωRaw] at this; rw [hm] at this; exact this
        | zero => simp
        | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
        | smul c y _ ih => rw [real_inner_smul_left, ih, mul_zero]
      have hcl : x ∈ closure {y : L2B | @inner ℝ L2B _ y w = 0} := closure_mono (fun y hy => h_span y hy) hx
      have hclosed : IsClosed {y : L2B | @inner ℝ L2B _ y w = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      rw [hclosed.closure_eq] at hcl
      exact hcl
    refine hβ_comp w hw_M fun n => ?_
    obtain ⟨m, hm⟩ := hpick_surj (Sum.inr n)
    have := hw_m m; dsimp [ωRaw] at this; rw [hm] at this; exact this
  let ω : HilbertBasis ℕ ℝ L2B := HilbertBasis.mkOfOrthogonalEqBot hω_ortho hω_bot
  have hω_eq : ∀ m : ℕ, ω m = ωRaw m := fun m =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hω_ortho hω_bot) m
  let lam : ℕ → ℝ := fun m => 1 - (γ m)⁻¹
  refine ⟨lam, ω, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m; dsimp [lam]
    have h1 : 1 < (γ m)⁻¹ := (one_lt_inv₀ (hγ_pos m)).mpr (hγ_lt1 m)
    linarith
  · dsimp [lam]
    have hlt : (γ 0)⁻¹ < (γ 1)⁻¹ := inv_strictAnti₀ (hγ_pos 1) hγ_1_lt
    linarith
  · intro m₁ m₂ hle
    dsimp [lam]
    have hinv : (γ m₁)⁻¹ ≤ (γ m₂)⁻¹ := inv_anti₀ (hγ_pos m₂) (hγ_anti hle)
    linarith
  · rw [tendsto_atBot]
    intro b
    let M : ℝ := max (1 - b) 1
    have hM : 0 < M := by dsimp [M]; positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hγ_zero) M⁻¹ (inv_pos.mpr hM)
    refine eventually_atTop.mpr ⟨N₀, fun m hm => ?_⟩
    have hd := hN₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos m)] at hd
    have hinv : M < (γ m)⁻¹ := (lt_inv_comm₀ (hγ_pos m) hM).mp hd
    dsimp [lam, M] at *; linarith [le_max_left (1 - b) 1]
  · intro m; rw [hω_eq m]; dsimp [ωRaw]
    cases pick m with
    | inl k => exact ψRad_mem_inH01 k
    | inr n => exact hβ_H01 n
  · intro m v hv; rw [hω_eq m]; dsimp [ωRaw, lam, γ]
    cases pick m with
    | inl k =>
      simp only [Sum.elim_inl, αRad, inv_inv]
      rw [ψRad_eigen_eq k v hv]; ring
    | inr n =>
      simp only [Sum.elim_inr]
      rw [hβ_weak n v hv]; ring
  · intro k
    obtain ⟨j, hj⟩ := hpick_surj (Sum.inl k)
    refine ⟨j, ?_⟩
    rw [hω_eq j]; dsimp [ωRaw]; rw [hj]; rfl

/-! ## Part 5: Radial Estimates, Lacunary Counterexample `v ∈ H₀¹(B5) ∩ L⁶(B5)`, and Refutation -/

/-- Sharp `L²` upper bound: `‖gL2 k‖ ≤ 2 √ω₄ · muRoot k`. -/
lemma gL2_norm_le (k : ℕ) : ‖gL2 k‖ ≤ 2 * Real.sqrt ω4 * muRoot k := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hsq : ‖gL2 k‖ ^ 2 ≤ (2 * Real.sqrt ω4 * μ) ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hae_sq : (fun x : EN 5 => ((gL2 k : EN 5 → ℝ) x) ^ 2) =ᵐ[μB] fun x => (gFun μ x) ^ 2 :=
      (gL2_coeFn k).mono fun x hx => by dsimp only; rw [hx]
    have hae_rad : (fun x : EN 5 => (gFun μ x) ^ 2) =ᵐ[μB] fun x => (gRad μ ‖x‖) ^ 2 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' B5_measurable, ae_iff]
      refine measure_mono_null (fun x hx => ?_ : {x : EN 5 | ¬(x ∈ B5 → (gFun μ x) ^ 2 = (gRad μ ‖x‖) ^ 2)} ⊆ {(0 : EN 5)}) (measure_singleton _)
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
      by_contra hne; exact hx.2 (by unfold gFun; rw [if_neg (Set.notMem_singleton_iff.mp hne)])
    rw [integral_congr_ae (hae_sq.trans hae_rad), integral_B5_radial (fun r => (gRad μ r) ^ 2)]
    have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ 4 * (gRad μ r) ^ 2 ≤ 4 * μ ^ 2 := fun r hr => by
      have hr0 : 0 < r := hr.1
      have h1 : r ^ 2 * |gRad μ r| ≤ 2 * μ := by
        unfold gRad
        rw [abs_div, abs_of_pos (pow_pos hr0 3)]
        have hrew : r ^ 2 * (|Real.sin (μ * r) - μ * r * Real.cos (μ * r)| / r ^ 3) =
            |Real.sin (μ * r) - μ * r * Real.cos (μ * r)| / r := by field_simp [hr0.ne']
        rw [hrew, div_le_iff₀ hr0]
        have hs : |Real.sin (μ * r)| ≤ μ * r := by
          have := Real.abs_sin_le_abs (x := μ * r); rwa [abs_of_pos (mul_pos hμ hr0)] at this
        have hc : |μ * r * Real.cos (μ * r)| ≤ μ * r := by
          rw [abs_mul, abs_of_pos (mul_pos hμ hr0)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_pos hμ hr0).le).trans (by rw [mul_one])
        calc |Real.sin (μ * r) - μ * r * Real.cos (μ * r)|
            ≤ |Real.sin (μ * r)| + |μ * r * Real.cos (μ * r)| := abs_sub _ _
          _ ≤ μ * r + μ * r := add_le_add hs hc
          _ = 2 * μ * r := by ring
      have hsq1 : (r ^ 2 * |gRad μ r|) ^ 2 ≤ (2 * μ) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (sq_nonneg r) (abs_nonneg (gRad μ r)), hμ]) h1
      have heq : (r ^ 2 * |gRad μ r|) ^ 2 = r ^ 4 * (gRad μ r) ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith
    have hi_lhs : IntegrableOn (fun r : ℝ => r ^ 4 * (gRad μ r) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_const (hs := by simp [Real.volume_Ioo]) (C := 4 * μ ^ 2)).mono' ?_ ?_
      · exact ((continuousOn_pow 4).mul ((ContinuousOn.div
          (by fun_prop) (continuousOn_pow 3) (fun r hr => pow_ne_zero 3 (Set.mem_Ioo.mp hr).1.ne')).pow 2)).aestronglyMeasurable
          measurableSet_Ioo
      · exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le 4) (sq_nonneg _))]
          exact hpt r hr)
    have hle_int : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 4 * (gRad μ r) ^ 2 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, (4 * μ ^ 2 : ℝ) :=
      setIntegral_mono_on hi_lhs (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul] at hle_int
    have hmul := mul_le_mul_of_nonneg_left hle_int ω4_pos.le
    have hrhs : (2 * Real.sqrt ω4 * μ) ^ 2 = ω4 * (4 * μ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ω4_pos.le]; ring
    linarith
  nlinarith [norm_nonneg (gL2 k), mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ω4)) hμ.le]

/-- Explicit `L⁶` lower bound: if `1 ≤ c^6 * (1 / (5 * 12^6 * ω4^2)) * (muRoot k)^7`, then
`1 ≤ eLpNorm (fun x => c * (ψRad k : EN 5 → ℝ) x) (ENNReal.ofReal 6) μB`. -/
lemma one_le_eLpNorm6_smul_ψRad (k : ℕ) (c : ℝ)
    (hbig : 1 ≤ c ^ 6 * (1 / (5 * 12 ^ 6 * ω4 ^ 2)) * (muRoot k) ^ 7) :
    (1 : ℝ≥0∞) ≤ eLpNorm (fun x : EN 5 => c * (ψRad k : EN 5 → ℝ) x) (ENNReal.ofReal 6) μB := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hμ_gt1 : 1 < μ := muRoot_gt_one k
  have hinv_lt1 : 1 / μ < 1 := (div_lt_one hμ).mpr hμ_gt1
  have h6_ne0 : ENNReal.ofReal (6 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have h6_neTop : ENNReal.ofReal (6 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h6_ne0 h6_neTop, ENNReal.toReal_ofReal (by norm_num)]
  have hball_sub : Metric.ball (0 : EN 5) (1 / μ) ⊆ B5 := fun x hx => by
    simp only [B5, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
  let M : ℝ := |c| * μ ^ 2 / (12 * Real.sqrt ω4)
  have hM_nn : 0 ≤ M := by dsimp [M]; have := ω4_pos; positivity
  have hball_vol_real : (volume : Measure (EN 5)).real (Metric.ball (0 : EN 5) (1 / μ)) =
      (ω4 / 5) * (1 / μ) ^ 5 := by
    have h1 : ∫ x in Metric.ball (0 : EN 5) (1 / μ), (1 : ℝ) =
        (volume : Measure (EN 5)).real (Metric.ball (0 : EN 5) (1 / μ)) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← h1]
    have hr := integral_ball_radial (R := 1 / μ) (by positivity) hinv_lt1.le (fun _ => (1 : ℝ))
    rw [hr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / μ)]
    simp only [mul_one, integral_pow]; norm_num; ring
  have hball_vol : μB (Metric.ball (0 : EN 5) (1 / μ)) = ENNReal.ofReal ((ω4 / 5) * (1 / μ) ^ 5) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hball_sub,
      ← hball_vol_real, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hlint_ge : ENNReal.ofReal (M ^ 6) * μB (Metric.ball (0 : EN 5) (1 / μ)) ≤
      ∫⁻ x, ‖c * (ψRad k : EN 5 → ℝ) x‖ₑ ^ (6 : ℝ) ∂μB := by
    have hconst_eq : ENNReal.ofReal (M ^ 6) * μB (Metric.ball (0 : EN 5) (1 / μ)) =
        ∫⁻ x, (Metric.ball (0 : EN 5) (1 / μ)).indicator (fun _ => ENNReal.ofReal (M ^ 6)) x ∂μB := by
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
    rw [hconst_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [Lp.coeFn_smul (‖gL2 k‖⁻¹) (gL2 k), gL2_coeFn k] with x hsm hg
    by_cases hx : x ∈ Metric.ball (0 : EN 5) (1 / μ)
    · rw [Set.indicator_of_mem hx]
      have hψx : (ψRad k : EN 5 → ℝ) x = ‖gL2 k‖⁻¹ * gFun μ x := by
        change ((‖gL2 k‖⁻¹ • gL2 k : L2B) : EN 5 → ℝ) x = _
        rw [hsm, Pi.smul_apply, smul_eq_mul, hg]
      have hxr : ‖x‖ < 1 / μ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hg_lb : μ ^ 3 / 6 ≤ gFun μ x := by
        by_cases hx0 : x = 0
        · subst hx0; unfold gFun; rw [if_pos rfl]; nlinarith [pow_pos hμ 3]
        · unfold gFun; rw [if_neg hx0]; unfold gRad
          have hnr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hs1 : μ * ‖x‖ ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hxr.le hμ.le; rwa [mul_one_div_cancel hμ.ne'] at this
          rw [le_div_iff₀ (pow_pos hnr 3)]
          have h := sin_sub_mul_cos_ge_of_le_one (mul_nonneg hμ.le hnr.le) hs1
          linarith [show (μ * ‖x‖) ^ 3 / 6 = μ ^ 3 / 6 * ‖x‖ ^ 3 by ring]
      have hψ_lb : μ ^ 2 / (12 * Real.sqrt ω4) ≤ (ψRad k : EN 5 → ℝ) x := by
        rw [hψx]
        have hinv_ge : (2 * Real.sqrt ω4 * μ)⁻¹ ≤ ‖gL2 k‖⁻¹ :=
          inv_anti₀ (gL2_norm_pos k) (gL2_norm_le k)
        calc μ ^ 2 / (12 * Real.sqrt ω4) = (2 * Real.sqrt ω4 * μ)⁻¹ * (μ ^ 3 / 6) := by
              have hsqω : Real.sqrt ω4 ≠ 0 := (Real.sqrt_pos.mpr ω4_pos).ne'
              field_simp [hμ.ne', hsqω]; ring
          _ ≤ ‖gL2 k‖⁻¹ * gFun μ x :=
              mul_le_mul hinv_ge hg_lb (by positivity) (inv_nonneg.mpr (norm_nonneg _))
      have habs_ge : M ≤ |c * (ψRad k : EN 5 → ℝ) x| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by have := ω4_pos; positivity) hψ_lb)]
        dsimp [M]; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hψ_lb (abs_nonneg c)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_natCast M 6]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM_nn habs_ge (by norm_num))
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have h1_le_prod : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M ^ 6) * μB (Metric.ball (0 : EN 5) (1 / μ)) := by
    rw [hball_vol, ← ENNReal.ofReal_mul (pow_nonneg hM_nn 6), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcalc : M ^ 6 * ((ω4 / 5) * (1 / μ) ^ 5) = c ^ 6 * (1 / (5 * 12 ^ 6 * ω4 ^ 2)) * μ ^ 7 := by
      dsimp [M]
      have hsq_abs : |c| ^ 6 = c ^ 6 := by
        calc |c| ^ 6 = (|c| ^ 2) ^ 3 := by ring
          _ = (c ^ 2) ^ 3 := by rw [sq_abs]
          _ = c ^ 6 := by ring
      have hsqrt6 : (Real.sqrt ω4) ^ 6 = ω4 ^ 3 := by
        calc (Real.sqrt ω4) ^ 6 = ((Real.sqrt ω4) ^ 2) ^ 3 := by ring
          _ = ω4 ^ 3 := by rw [Real.sq_sqrt ω4_pos.le]
      rw [div_pow, mul_pow, mul_pow, hsq_abs, hsqrt6]
      have hωne : ω4 ≠ 0 := ω4_pos.ne'
      field_simp [hμ.ne', hωne]
    linarith
  have h1_le_lint : (1 : ℝ≥0∞) ≤ ∫⁻ x, ‖c * (ψRad k : EN 5 → ℝ) x‖ₑ ^ (6 : ℝ) ∂μB :=
    h1_le_prod.trans hlint_ge
  calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / (6 : ℝ)) := (ENNReal.one_rpow _).symm
    _ ≤ (∫⁻ x, ‖c * (ψRad k : EN 5 → ℝ) x‖ₑ ^ (6 : ℝ) ∂μB) ^ (1 / (6 : ℝ)) :=
        ENNReal.rpow_le_rpow h1_le_lint (by norm_num)

/-! ### Smooth Radial Test Functions `vTest k` & Inner Product Lower Bound -/

private noncomputable def bMid : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma bMid_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 4) : bMid r = 0 :=
  bMid.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; change (1 / 4 : ℝ) ≤ _; linarith)

private lemma bMid_eq_zero_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) : bMid r = 0 :=
  bMid.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; change (1 / 4 : ℝ) ≤ _; linarith)

private lemma bMid_eq_one_on_mid {r : ℝ} (h1 : 3 / 8 ≤ r) (h2 : r ≤ 5 / 8) : bMid r = 1 :=
  bMid.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; change -((1 / 8 : ℝ)) ≤ r - 1 / 2 ∧ r - 1 / 2 ≤ 1 / 8; constructor <;> linarith)

private lemma exists_bound_deriv_bMid : ∃ Mb : ℝ, 1 ≤ Mb ∧ ∀ r : ℝ, |deriv bMid r| ≤ Mb := by
  have hcont : Continuous (deriv bMid) :=
    (contDiff_one_iff_deriv.mp (bMid.contDiff (n := (1 : ℕ∞)))).2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
  · exact (Real.norm_eq_abs _ ▸ hM r hr).trans (le_max_left _ _)
  · simp only [Set.mem_Icc, not_and_or, not_le] at hr
    rcases hr with h1 | h2
    · have hev : (bMid : ℝ → ℝ) =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr h1)) fun s hs =>
          bMid_eq_zero_of_le (Set.mem_Iio.mp hs).le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · have hev : (bMid : ℝ → ℝ) =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h2)) fun s hs =>
          bMid_eq_zero_of_ge (Set.mem_Ioi.mp hs).le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

private noncomputable def MbMid : ℝ := exists_bound_deriv_bMid.choose

private lemma MbMid_ge_one : 1 ≤ MbMid := exists_bound_deriv_bMid.choose_spec.1

private lemma abs_deriv_bMid_le (r : ℝ) : |deriv bMid r| ≤ MbMid := exists_bound_deriv_bMid.choose_spec.2 r

/-- Smooth radial test function `vTest k x = -μ_k⁻¹ (bMid ‖x‖ / ‖x‖²) cos(μ_k ‖x‖)` supported in `1/4 ≤ ‖x‖ ≤ 3/4`. -/
private noncomputable def vTest (k : ℕ) (x : EN 5) : ℝ :=
  if ‖x‖ < 1 / 8 then 0 else -(muRoot k)⁻¹ * (bMid ‖x‖ / ‖x‖ ^ 2) * Real.cos (muRoot k * ‖x‖)

private lemma vTest_isTestFunOn (k : ℕ) : IsTestFunOn B5 (vTest k) := by
  let μ := muRoot k
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (vTest k) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < 1 / 4
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : EN 5) (1 / 4) by
          simpa [Metric.mem_ball, dist_zero_right] using hx)) fun y hy => by
          have hy4 : ‖y‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          unfold vTest; split_ifs with h8
          · rfl
          · rw [bMid_eq_zero_of_le hy4.le, zero_div, mul_zero, zero_mul])
    · push Not at hx
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; norm_num at hx
      have hrad : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN 5 => -(μ)⁻¹ * (bMid ‖y‖ / ‖y‖ ^ 2) * Real.cos (μ * ‖y‖)) x :=
        (contDiffAt_const.mul ((bMid.contDiff.contDiffAt.comp x (contDiffAt_norm_EN5 hx0)).div
          ((contDiffAt_norm_EN5 hx0).pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)))).mul
          (Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul (contDiffAt_norm_EN5 hx0)))
      exact hrad.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (by show (1 / 8 : ℝ) < ‖x‖; linarith))
          fun y hy => by unfold vTest; rw [if_neg (not_lt.mpr (Set.mem_ofPred_eq.mp hy).le)])
  have hsupp : tsupport (vTest k) ⊆ Metric.closedBall (0 : EN 5) (3 / 4) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact (Function.mem_support.mp hx) (by unfold vTest; split_ifs <;> simp [bMid_eq_zero_of_ge hgt.le])
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN 5) (3 / 4))
    (subset_tsupport _ |>.trans hsupp),
    hsupp.trans fun x hx => by
      simp only [B5, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith⟩

private lemma abs_vTest_le (k : ℕ) (x : EN 5) : |vTest k x| ≤ 16 / muRoot k := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  unfold vTest; split_ifs with h8
  · rw [abs_zero]; positivity
  · by_cases h4 : ‖x‖ ≤ 1 / 4
    · rw [bMid_eq_zero_of_le h4, zero_div, mul_zero, zero_mul, abs_zero]; positivity
    · push Not at h4
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hμ, abs_div,
        abs_of_nonneg bMid.nonneg, abs_of_pos (sq_pos_of_pos (by linarith))]
      have hinv : 1 / ‖x‖ ^ 2 ≤ 16 := by
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
      have hq : bMid ‖x‖ / ‖x‖ ^ 2 ≤ 16 := by
        calc bMid ‖x‖ / ‖x‖ ^ 2 ≤ 1 / ‖x‖ ^ 2 := div_le_div_of_nonneg_right bMid.le_one (sq_nonneg _)
          _ ≤ 16 := hinv
      calc μ⁻¹ * (bMid ‖x‖ / ‖x‖ ^ 2) * |Real.cos (μ * ‖x‖)|
          ≤ μ⁻¹ * 16 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hμ.le))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 16 / μ := by ring

private lemma abs_pderiv_vTest_le (k : ℕ) (j : Fin 5) (x : EN 5) :
    |pderiv j (vTest k) x| ≤ 16 * MbMid + 144 := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hμ1 : 1 ≤ μ := (muRoot_gt_one k).le
  have hMb := MbMid_ge_one
  by_cases h4 : ‖x‖ < 1 / 4
  · have hev : vTest k =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : EN 5) (1 / 4) by
        simpa [Metric.mem_ball, dist_zero_right] using h4)) fun y hy => by
        have hy4 : ‖y‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        unfold vTest; split_ifs <;> simp [bMid_eq_zero_of_le hy4.le]
    have h0 : pderiv j (vTest k) x = 0 := by unfold pderiv; rw [hev.fderiv_eq, fderiv_const_apply]; simp
    rw [h0, abs_zero]; positivity
  · push Not at h4
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at h4; norm_num at h4
    let F : ℝ → ℝ := fun r => -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r)
    have hr0 : 0 < ‖x‖ := by linarith
    have hF_d : HasDerivAt F
        (-μ⁻¹ * ((deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4) * Real.cos (μ * ‖x‖) +
          (bMid ‖x‖ / ‖x‖ ^ 2) * Real.sin (μ * ‖x‖)) ‖x‖ := by
      have hb_d : HasDerivAt (bMid : ℝ → ℝ) (deriv bMid ‖x‖) ‖x‖ :=
        ((bMid.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasDerivAt
      have hsq_d : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ‖x‖) ‖x‖ :=
        ((hasDerivAt_id ‖x‖).pow 2).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
      have hq_d := hb_d.div hsq_d (pow_ne_zero 2 hr0.ne')
      have hcos_d : HasDerivAt (fun r : ℝ => Real.cos (μ * r)) (-μ * Real.sin (μ * ‖x‖)) ‖x‖ := by
        have hlin : HasDerivAt (fun r : ℝ => μ * r) μ ‖x‖ := ((hasDerivAt_id ‖x‖).const_mul μ).congr_deriv (by simp)
        exact ((Real.hasDerivAt_cos (μ * ‖x‖)).comp ‖x‖ hlin).congr_deriv (by ring)
      have hmul := (hq_d.const_mul (-μ⁻¹)).mul hcos_d
      refine hmul.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp [hμ.ne', hr0.ne']
    have hev : vTest k =ᶠ[𝓝 x] fun y : EN 5 => F ‖y‖ :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (by show (1 / 8 : ℝ) < ‖x‖; linarith))
        fun y hy => by unfold vTest; rw [if_neg (not_lt.mpr (Set.mem_ofPred_eq.mp hy).le)]
    have hpd : pderiv j (vTest k) x =
        (-μ⁻¹ * ((deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4) * Real.cos (μ * ‖x‖) +
          (bMid ‖x‖ / ‖x‖ ^ 2) * Real.sin (μ * ‖x‖)) * (x j / ‖x‖) := by
      have hEq : pderiv j (vTest k) x = pderiv j (fun y : EN 5 => F ‖y‖) x := by
        unfold pderiv; rw [hev.fderiv_eq]
      rw [hEq]
      have hdiffF : DifferentiableAt ℝ (fun y : EN 5 => F ‖y‖) x :=
        ((vTest_isTestFunOn k).1.differentiable (by simp) x).congr_of_eventuallyEq hev.symm
      exact pderiv_radial_eq hx0 hF_d hdiffF j
    rw [hpd, abs_mul]
    have hcoord : |x j / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact abs_coord_le_norm x j
    have hinv1 : 1 / ‖x‖ ≤ 4 := by rw [div_le_iff₀ hr0]; linarith
    have hinv2 : 1 / ‖x‖ ^ 2 ≤ 16 := by rw [div_le_iff₀ (sq_pos_of_pos hr0)]; nlinarith
    have hinv3 : 1 / ‖x‖ ^ 3 ≤ 64 := by
      have : 1 / ‖x‖ ^ 3 = (1 / ‖x‖ ^ 2) * (1 / ‖x‖) := by ring
      rw [this]; nlinarith [div_nonneg zero_le_one (sq_nonneg ‖x‖), div_nonneg zero_le_one hr0.le]
    have hμinv : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1
    have ht1 : |-μ⁻¹ * ((deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4) * Real.cos (μ * ‖x‖)| ≤
        16 * MbMid + 128 := by
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hμ]
      have hfrac : |(deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4| ≤ 16 * MbMid + 128 := by
        have hsplit : (deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4 =
            deriv bMid ‖x‖ * (1 / ‖x‖ ^ 2) - 2 * bMid ‖x‖ * (1 / ‖x‖ ^ 3) := by field_simp [hr0.ne']
        rw [hsplit]
        calc |deriv bMid ‖x‖ * (1 / ‖x‖ ^ 2) - 2 * bMid ‖x‖ * (1 / ‖x‖ ^ 3)|
            ≤ |deriv bMid ‖x‖ * (1 / ‖x‖ ^ 2)| + |2 * bMid ‖x‖ * (1 / ‖x‖ ^ 3)| := abs_sub _ _
          _ = |deriv bMid ‖x‖| * (1 / ‖x‖ ^ 2) + 2 * bMid ‖x‖ * (1 / ‖x‖ ^ 3) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖x‖ ^ 2),
                abs_two, abs_of_nonneg bMid.nonneg, abs_of_pos (by positivity : 0 < 1 / ‖x‖ ^ 3)]
          _ ≤ MbMid * 16 + 2 * 1 * 64 := add_le_add
              (mul_le_mul (abs_deriv_bMid_le ‖x‖) hinv2 (by positivity) (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_left bMid.le_one zero_le_two) hinv3 (by positivity) (by positivity))
          _ = 16 * MbMid + 128 := by ring
      calc μ⁻¹ * |(deriv bMid ‖x‖ * ‖x‖ ^ 2 - bMid ‖x‖ * (2 * ‖x‖)) / ‖x‖ ^ 4| * |Real.cos (μ * ‖x‖)|
          ≤ 1 * (16 * MbMid + 128) * 1 := mul_le_mul (mul_le_mul hμinv hfrac (abs_nonneg _) zero_le_one)
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 16 * MbMid + 128 := by ring
    have ht2 : |(bMid ‖x‖ / ‖x‖ ^ 2) * Real.sin (μ * ‖x‖)| ≤ 16 := by
      rw [abs_mul, abs_div, abs_of_nonneg bMid.nonneg, abs_of_pos (sq_pos_of_pos hr0)]
      calc (bMid ‖x‖ / ‖x‖ ^ 2) * |Real.sin (μ * ‖x‖)|
          ≤ (1 / ‖x‖ ^ 2) * 1 := mul_le_mul (div_le_div_of_nonneg_right bMid.le_one (sq_nonneg _))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ 16 := by rw [mul_one]; exact hinv2
    calc _ ≤ (16 * MbMid + 128 + 16) * 1 := mul_le_mul ((abs_add_le _ _).trans (add_le_add ht1 ht2))
            hcoord (abs_nonneg _) (by positivity)
      _ = 16 * MbMid + 144 := by ring

/-- Lift `vTest k` to `H01B`. -/
private noncomputable def vH01 (k : ℕ) : H01B :=
  H01B.mk (testFun_mem_inH01 (vTest_isTestFunOn k)).choose
    (testFun_mem_inH01 (vTest_isTestFunOn k)).choose_spec.choose_spec.2.2.2

private lemma vH01_val_coeFn (k : ℕ) : ((vH01 k).val : EN 5 → ℝ) =ᵐ[μB] vTest k :=
  (testFun_mem_inH01 (vTest_isTestFunOn k)).choose_spec.choose_spec.1

private lemma vH01_grad_coeFn (k : ℕ) (j : Fin 5) :
    (weakGrad B5 (vH01 k).val j : EN 5 → ℝ) =ᵐ[μB] pderiv j (vTest k) := by
  have hwg := (testFun_mem_inH01 (vTest_isTestFunOn k)).choose_spec.choose_spec.2.2.1
  have hge := (testFun_mem_inH01 (vTest_isTestFunOn k)).choose_spec.choose_spec.2.1 j
  have heq : weakGrad B5 (vH01 k).val = (testFun_mem_inH01 (vTest_isTestFunOn k)).choose_spec.choose :=
    weakGrad_eq_of_hasWeakGradOn hwg
  rw [heq]; exact hge

private noncomputable def CL2v : ℝ := 16 * Real.sqrt ((volume : Measure (EN 5)).real B5) + 1

private lemma CL2v_pos : 0 < CL2v := by unfold CL2v; positivity

private lemma vH01_val_norm_le (k : ℕ) : ‖(vH01 k).val‖ ≤ CL2v / muRoot k := by
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hsq : ‖(vH01 k).val‖ ^ 2 ≤ (16 * Real.sqrt ((volume : Measure (EN 5)).real B5) / μ) ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hae_sq : (fun x : EN 5 => (((vH01 k).val : EN 5 → ℝ) x) ^ 2) =ᵐ[μB] fun x => (vTest k x) ^ 2 :=
      (vH01_val_coeFn k).mono fun x hx => by dsimp only; rw [hx]
    rw [integral_congr_ae hae_sq]
    have hiL : IntegrableOn (fun x : EN 5 => (vTest k x) ^ 2) B5 volume :=
      integrableOn_sq_of_continuous_compactSupport (vTest_isTestFunOn k).1.continuous (vTest_isTestFunOn k).2.1
    calc ∫ x in B5, (vTest k x) ^ 2
        ≤ ∫ x in B5, (16 / μ) ^ 2 :=
          integral_mono_ae hiL (integrableOn_const (hs := B5_vol_lt_top.ne)) (ae_of_all _ fun x => by
            dsimp only; rw [← sq_abs (vTest k x)]
            exact sq_le_sq' (by linarith [abs_nonneg (vTest k x), show (0 : ℝ) ≤ 16 / μ by positivity]) (abs_vTest_le k x))
      _ = (volume : Measure (EN 5)).real B5 * (16 / μ) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ = (16 * Real.sqrt ((volume : Measure (EN 5)).real B5) / μ) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Measure.real, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
  have hle1 : ‖(vH01 k).val‖ ≤ 16 * Real.sqrt ((volume : Measure (EN 5)).real B5) / μ := by
    nlinarith [norm_nonneg (vH01 k).val, show (0 : ℝ) ≤ 16 * Real.sqrt ((volume : Measure (EN 5)).real B5) / μ by positivity]
  exact hle1.trans (div_le_div_of_nonneg_right (by unfold CL2v; linarith) hμ.le)

private noncomputable def CH1v : ℝ :=
  Real.sqrt ((16 ^ 2 + 5 * (16 * MbMid + 144) ^ 2) * (volume : Measure (EN 5)).real B5) + 1

private lemma vH01_norm_le (k : ℕ) : ‖vH01 k‖ ≤ CH1v := by
  have hμ1 : 1 ≤ muRoot k := (muRoot_gt_one k).le
  have hsq : ‖vH01 k‖ ^ 2 ≤ (16 ^ 2 + 5 * (16 * MbMid + 144) ^ 2) * (volume : Measure (EN 5)).real B5 := by
    rw [H01B.norm_sq_eq]
    have hv_sq : ‖(vH01 k).val‖ ^ 2 ≤ 16 ^ 2 * (volume : Measure (EN 5)).real B5 := by
      rw [l2_norm_sq_eq_integral]
      have hae_sq : (fun x : EN 5 => (((vH01 k).val : EN 5 → ℝ) x) ^ 2) =ᵐ[μB] fun x => (vTest k x) ^ 2 :=
        (vH01_val_coeFn k).mono fun x hx => by dsimp only; rw [hx]
      rw [integral_congr_ae hae_sq]
      have hiL : IntegrableOn (fun x : EN 5 => (vTest k x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport (vTest_isTestFunOn k).1.continuous (vTest_isTestFunOn k).2.1
      calc ∫ x in B5, (vTest k x) ^ 2
          ≤ ∫ x in B5, (16 : ℝ) ^ 2 :=
            integral_mono_ae hiL (integrableOn_const (hs := B5_vol_lt_top.ne)) (ae_of_all _ fun x => by
              dsimp only; rw [← sq_abs (vTest k x)]
              have hle16 : |vTest k x| ≤ 16 := (abs_vTest_le k x).trans (div_le_self (by norm_num) hμ1)
              exact sq_le_sq' (by linarith [abs_nonneg (vTest k x)]) hle16)
        _ = 16 ^ 2 * (volume : Measure (EN 5)).real B5 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hg_sq : ∀ j : Fin 5, ‖weakGrad B5 (vH01 k).val j‖ ^ 2 ≤ (16 * MbMid + 144) ^ 2 * (volume : Measure (EN 5)).real B5 := fun j => by
      rw [l2_norm_sq_eq_integral]
      have hae_sq : (fun x : EN 5 => ((weakGrad B5 (vH01 k).val j : EN 5 → ℝ) x) ^ 2) =ᵐ[μB] fun x => (pderiv j (vTest k) x) ^ 2 :=
        (vH01_grad_coeFn k j).mono fun x hx => by dsimp only; rw [hx]
      rw [integral_congr_ae hae_sq]
      have hiL : IntegrableOn (fun x : EN 5 => (pderiv j (vTest k) x) ^ 2) B5 volume :=
        integrableOn_sq_of_continuous_compactSupport (contDiff_pderiv (vTest_isTestFunOn k).1 j).continuous
          (hasCompactSupport_pderiv (vTest_isTestFunOn k).2.1 j)
      have hMb := MbMid_ge_one
      calc ∫ x in B5, (pderiv j (vTest k) x) ^ 2
          ≤ ∫ x in B5, (16 * MbMid + 144) ^ 2 :=
            integral_mono_ae hiL (integrableOn_const (hs := B5_vol_lt_top.ne)) (ae_of_all _ fun x => by
              dsimp only; rw [← sq_abs (pderiv j (vTest k) x)]
              exact sq_le_sq' (by linarith [abs_nonneg (pderiv j (vTest k) x)]) (abs_pderiv_vTest_le k j x))
        _ = (16 * MbMid + 144) ^ 2 * (volume : Measure (EN 5)).real B5 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hg_sq j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  have h1 : ‖vH01 k‖ ≤ Real.sqrt ((16 ^ 2 + 5 * (16 * MbMid + 144) ^ 2) * (volume : Measure (EN 5)).real B5) :=
    (Real.sqrt_sq (norm_nonneg (vH01 k))).symm ▸ Real.sqrt_le_sqrt hsq
  unfold CH1v; linarith

/-- Crucial diagonal inner product lower bound: for `k ≥ kMin`, `⟨(vH01 k).val, ψRad k⟩ ≥ (√ω₄ / 32) / muRoot k`! -/
private lemma exists_kMin_vH01_inner_ge :
    ∃ kMin : ℕ, ∀ k : ℕ, kMin ≤ k →
      (Real.sqrt ω4 / 32) / muRoot k ≤ @inner ℝ L2B _ (vH01 k).val (ψRad k) := by
  obtain ⟨kMin, hkMin⟩ := eventually_atTop.mp ((tendsto_atTop.mp muRoot_tendsto) (16 * (1 + MbMid / 8)))
  refine ⟨kMin, fun k hk => ?_⟩
  let μ := muRoot k
  have hμ : 0 < μ := muRoot_pos k
  have hμ_big : 16 * (1 + MbMid / 8) ≤ μ := hkMin k hk
  have hMb := MbMid_ge_one
  -- Compute `⟨(vH01 k).val, gL2 k⟩ ≥ ω4 / 16` via `integral_B5_radial` + 1D IBP!
  have hg_inner : ω4 / 16 ≤ @inner ℝ L2B _ (vH01 k).val (gL2 k) := by
    rw [L2.inner_def]
    have hae : (fun x => @inner ℝ ℝ _ (((vH01 k).val : EN 5 → ℝ) x) ((gL2 k : EN 5 → ℝ) x)) =ᵐ[μB]
        fun x => (if ‖x‖ < 1 / 8 then 0 else -(μ)⁻¹ * (bMid ‖x‖ / ‖x‖ ^ 2) * Real.cos (μ * ‖x‖) * gRad μ ‖x‖) := by
      filter_upwards [vH01_val_coeFn k, gL2_coeFn k] with x hv hg
      simp only [RCLike.inner_apply, conj_trivial, hv, hg]
      unfold vTest gFun
      by_cases h8 : ‖x‖ < 1 / 8
      · rw [if_pos h8, if_pos h8, mul_zero]
      · have hx0 : x ≠ 0 := fun h0 => h8 (by rw [h0, norm_zero]; norm_num)
        rw [if_neg h8, if_neg h8, if_neg hx0]; ring
    rw [integral_congr_ae hae, integral_B5_radial (fun r => if r < 1 / 8 then 0 else -(μ)⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r)]
    suffices hint : 1 / 16 ≤ ∫ r in Set.Ioo (0 : ℝ) 1,
        r ^ 4 * (if r < 1 / 8 then 0 else -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r) by
      nlinarith [ω4_pos]
    have hcongr_Ioo : ∫ r in Set.Ioo (0 : ℝ) 1,
          r ^ 4 * (if r < 1 / 8 then 0 else -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r) =
        ∫ r in (1 / 4 : ℝ)..(3 / 4),
          ((1 / 2) * bMid r + (1 / 2) * (bMid r * Real.cos (2 * μ * r)) -
            (1 / (2 * μ * r)) * bMid r * Real.sin (2 * μ * r)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hzero_out : ∀ r : ℝ, r ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) →
          r ^ 4 * (if r < 1 / 8 then 0 else -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r) = 0 := by
        intro r hr
        simp only [Set.mem_Ioo, not_and, not_lt] at hr
        by_cases h1 : r ≤ 1 / 4
        · split_ifs
          · ring
          · rw [bMid_eq_zero_of_le h1]; ring
        · have h2 : 3 / 4 ≤ r := hr (not_le.mp h1)
          split_ifs
          · ring
          · rw [bMid_eq_zero_of_ge h2]; ring
      have hsplit : (∫ r in (0 : ℝ)..1,
            r ^ 4 * (if r < 1 / 8 then 0 else -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r)) =
          ∫ r in (1 / 4 : ℝ)..(3 / 4),
            r ^ 4 * (if r < 1 / 8 then 0 else -μ⁻¹ * (bMid r / r ^ 2) * Real.cos (μ * r) * gRad μ r) := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; ext r
        by_cases hm : r ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4)
        · have hm01 : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm01]
        · rw [Set.indicator_of_notMem hm]
          by_cases hm01 : r ∈ Set.Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hm01]
            apply hzero_out r
            intro hoo; exact hm ⟨hoo.1, hoo.2.le⟩
          · rw [Set.indicator_of_notMem hm01]
      rw [hsplit]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hr
      have hr_pos : 0 < r := by linarith [hr.1]
      rw [if_neg (by linarith [hr.1])]
      unfold gRad
      have hcos2 : Real.cos (2 * μ * r) = 2 * (Real.cos (μ * r)) ^ 2 - 1 := by
        rw [show 2 * μ * r = 2 * (μ * r) by ring, Real.cos_two_mul]
      have hsin2 : Real.sin (2 * μ * r) = 2 * Real.sin (μ * r) * Real.cos (μ * r) := by
        rw [show 2 * μ * r = 2 * (μ * r) by ring, Real.sin_two_mul]
      rw [hcos2, hsin2]
      field_simp [hμ.ne', hr_pos.ne']; ring
    rw [hcongr_Ioo]
    have hi1 : IntervalIntegrable (fun r => (1 / 2 : ℝ) * bMid r) volume (1 / 4) (3 / 4) :=
      (continuous_const.mul bMid.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun r => (1 / 2 : ℝ) * (bMid r * Real.cos (2 * μ * r))) volume (1 / 4) (3 / 4) :=
      (continuous_const.mul (bMid.continuous.mul (by fun_prop))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun r => (1 / (2 * μ * r)) * bMid r * Real.sin (2 * μ * r)) volume (1 / 4) (3 / 4) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
      exact ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun r hr => mul_ne_zero (by positivity) (by dsimp only [id]; linarith [hr.1])).mul bMid.continuous.continuousOn).mul (by fun_prop)
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    -- Term 1: `∫ (1/2) bMid r ≥ 1/8`
    have hT1 : 1 / 8 ≤ ∫ r in (1 / 4 : ℝ)..(3 / 4), (1 / 2 : ℝ) * bMid r := by
      have hi_sub : ∀ a b : ℝ, IntervalIntegrable (fun r => (1 / 2 : ℝ) * bMid r) volume a b := fun a b =>
        (continuous_const.mul bMid.continuous).intervalIntegrable a b
      have h12 : (∫ r in (1 / 4 : ℝ)..(3 / 4), (1 / 2 : ℝ) * bMid r) =
          (∫ r in (1 / 4 : ℝ)..(3 / 8), (1 / 2 : ℝ) * bMid r) +
          ((∫ r in (3 / 8 : ℝ)..(5 / 8), (1 / 2 : ℝ) * bMid r) +
           (∫ r in (5 / 8 : ℝ)..(3 / 4), (1 / 2 : ℝ) * bMid r)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hi_sub (3 / 8) (5 / 8)) (hi_sub (5 / 8) (3 / 4)),
            intervalIntegral.integral_add_adjacent_intervals (hi_sub (1 / 4) (3 / 8)) (hi_sub (3 / 8) (3 / 4))]
      have hnn1 : 0 ≤ ∫ r in (1 / 4 : ℝ)..(3 / 8), (1 / 2 : ℝ) * bMid r :=
        intervalIntegral.integral_nonneg (by norm_num) fun r _ => mul_nonneg (by norm_num) bMid.nonneg
      have hnn3 : 0 ≤ ∫ r in (5 / 8 : ℝ)..(3 / 4), (1 / 2 : ℝ) * bMid r :=
        intervalIntegral.integral_nonneg (by norm_num) fun r _ => mul_nonneg (by norm_num) bMid.nonneg
      have hmid : ∫ r in (3 / 8 : ℝ)..(5 / 8), (1 / 2 : ℝ) * bMid r = 1 / 8 := by
        have hc : ∫ r in (3 / 8 : ℝ)..(5 / 8), (1 / 2 : ℝ) * bMid r = ∫ r in (3 / 8 : ℝ)..(5 / 8), (1 / 2 : ℝ) :=
          intervalIntegral.integral_congr fun r hr => by
            rw [Set.uIcc_of_le (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)] at hr
            rw [bMid_eq_one_on_mid hr.1 hr.2, mul_one]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      linarith
    -- Term 2: 1D IBP on `[1/4, 3/4]` gives `|∫ (1/2) bMid cos(2μr)| ≤ MbMid / (8 μ)`!
    have hT2 : |∫ r in (1 / 4 : ℝ)..(3 / 4), (1 / 2 : ℝ) * (bMid r * Real.cos (2 * μ * r))| ≤ MbMid / (8 * μ) := by
      have hibp : ∫ r in (1 / 4 : ℝ)..(3 / 4), bMid r * Real.cos (2 * μ * r) =
          - ∫ r in (1 / 4 : ℝ)..(3 / 4), deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ)) := by
        let G : ℝ → ℝ := fun r => bMid r * (Real.sin (2 * μ * r) / (2 * μ))
        have hGd : ∀ r : ℝ, HasDerivAt G
            (deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ)) + bMid r * Real.cos (2 * μ * r)) r := fun r => by
          have hb : HasDerivAt (bMid : ℝ → ℝ) (deriv bMid r) r := ((bMid.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero r).hasDerivAt
          have hs : HasDerivAt (fun t => Real.sin (2 * μ * t) / (2 * μ)) (Real.cos (2 * μ * r)) r := by
            have hl : HasDerivAt (fun t => 2 * μ * t) (2 * μ) r := ((hasDerivAt_id r).const_mul (2 * μ)).congr_deriv (by simp)
            exact (((Real.hasDerivAt_sin (2 * μ * r)).comp r hl).div_const (2 * μ)).congr_deriv (by
              field_simp [hμ.ne'])
          exact (hb.mul hs).congr_deriv (by ring)
        have hcont_d : Continuous (deriv bMid) := (contDiff_one_iff_deriv.mp (bMid.contDiff (n := (1 : ℕ∞)))).2
        have hiA : IntervalIntegrable (fun r => deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ))) volume (1 / 4) (3 / 4) :=
          (hcont_d.mul (by fun_prop)).intervalIntegrable _ _
        have hiB : IntervalIntegrable (fun r => bMid r * Real.cos (2 * μ * r)) volume (1 / 4) (3 / 4) :=
          (bMid.continuous.mul (by fun_prop)).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 / 4 : ℝ)) (b := 3 / 4)
          (fun r _ => hGd r) (hiA.add hiB)
        rw [intervalIntegral.integral_add hiA hiB] at hftc
        have hG1 : G (1 / 4) = 0 := by dsimp [G]; rw [bMid_eq_zero_of_le le_rfl, zero_mul]
        have hG2 : G (3 / 4) = 0 := by dsimp [G]; rw [bMid_eq_zero_of_ge le_rfl, zero_mul]
        linarith
      rw [intervalIntegral.integral_const_mul, hibp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hle_ibp : |∫ r in (1 / 4 : ℝ)..(3 / 4), deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ))| ≤
          (MbMid / (2 * μ)) * (3 / 4 - 1 / 4) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 3 / 4)
          (f := fun r => deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ)))
          (C := MbMid / (2 * μ)) fun r _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * μ)]
            calc |deriv bMid r| * (|Real.sin (2 * μ * r)| / (2 * μ))
                ≤ MbMid * (1 / (2 * μ)) := mul_le_mul (abs_deriv_bMid_le r)
                    (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (by positivity) (by positivity)
              _ = MbMid / (2 * μ) := by ring
        rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 4)] at hle
        exact hle
      calc (1 / 2) * |∫ r in (1 / 4 : ℝ)..(3 / 4), deriv bMid r * (Real.sin (2 * μ * r) / (2 * μ))|
          ≤ (1 / 2) * ((MbMid / (2 * μ)) * (3 / 4 - 1 / 4)) := mul_le_mul_of_nonneg_left hle_ibp (by norm_num)
        _ = MbMid / (8 * μ) := by ring
    -- Term 3: `|∫ (1/(2μr)) bMid sin(2μr)| ≤ 1 / μ`!
    have hT3 : |∫ r in (1 / 4 : ℝ)..(3 / 4), (1 / (2 * μ * r)) * bMid r * Real.sin (2 * μ * r)| ≤ 1 / μ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 3 / 4)
        (f := fun r => (1 / (2 * μ * r)) * bMid r * Real.sin (2 * μ * r))
        (C := 2 / μ) fun r hr => by
          rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hr
          have hr4 : 1 / 4 < r := hr.1
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * μ * r)),
            abs_of_nonneg bMid.nonneg]
          have h1 : 1 / (2 * μ * r) ≤ 2 / μ := by
            rw [div_le_div_iff₀ (by positivity) hμ]; nlinarith
          calc 1 / (2 * μ * r) * bMid r * |Real.sin (2 * μ * r)|
              ≤ (2 / μ) * 1 * 1 := mul_le_mul (mul_le_mul h1 bMid.le_one bMid.nonneg (by positivity))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 / μ := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 4)] at hle
      linarith [show (2 / μ) * (3 / 4 - 1 / 4) = 1 / μ by ring]
    have herr : (1 + MbMid / 8) / μ ≤ 1 / 16 := by
      rw [div_le_iff₀ hμ]; linarith
    have h23 : MbMid / (8 * μ) + 1 / μ = (1 + MbMid / 8) / μ := by ring
    linarith [(abs_le.mp hT2).1, (abs_le.mp hT3).2]
  -- Divide by `‖gL2 k‖ ≤ 2 √ω₄ μ`!
  unfold ψRad
  rw [real_inner_smul_right]
  have hinv_ge : (2 * Real.sqrt ω4 * μ)⁻¹ ≤ ‖gL2 k‖⁻¹ := inv_anti₀ (gL2_norm_pos k) (gL2_norm_le k)
  calc (Real.sqrt ω4 / 32) / μ = (2 * Real.sqrt ω4 * μ)⁻¹ * (ω4 / 16) := by
        have hsqω : Real.sqrt ω4 ≠ 0 := (Real.sqrt_pos.mpr ω4_pos).ne'
        have hsq : Real.sqrt ω4 * Real.sqrt ω4 = ω4 := Real.mul_self_sqrt ω4_pos.le
        field_simp [hμ.ne', hsqω]; linarith
    _ ≤ ‖gL2 k‖⁻¹ * @inner ℝ L2B _ (vH01 k).val (gL2 k) :=
        mul_le_mul hinv_ge hg_inner (by have := ω4_pos; positivity) (inv_nonneg.mpr (norm_nonneg _))

/-- Bessel decay in `H01B`: for any `u : H01B`, `muRoot k * |⟨u.val, ψRad k⟩| → 0`. -/
private lemma bessel_decay_H01 (u : H01B) :
    Tendsto (fun k : ℕ => muRoot k * |@inner ℝ L2B _ u.val (ψRad k)|) atTop (𝓝 0) := by
  let e : ℕ → H01B := fun k => (Real.sqrt (1 + (muRoot k) ^ 2))⁻¹ • H01B.mk (ψRad k) (ψRad_mem_inH01 k)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro m n
    change @inner ℝ H01B _ ((Real.sqrt (1 + (muRoot m) ^ 2))⁻¹ • H01B.mk (ψRad m) (ψRad_mem_inH01 m))
      ((Real.sqrt (1 + (muRoot n) ^ 2))⁻¹ • H01B.mk (ψRad n) (ψRad_mem_inH01 n)) = _
    rw [real_inner_smul_left (F := H01B), real_inner_smul_right (F := H01B), H01B.inner_eq, H01B.mk_val, H01B.mk_val,
      ψRad_eigen_eq m (ψRad n) (ψRad_mem_inH01 n), orthonormal_iff_ite.mp ψRad_orthonormal m n]
    split_ifs with h
    · subst h
      have hp : 0 < 1 + (muRoot m) ^ 2 := by positivity
      have hsq : Real.sqrt (1 + (muRoot m) ^ 2) * Real.sqrt (1 + (muRoot m) ^ 2) = 1 + (muRoot m) ^ 2 :=
        Real.mul_self_sqrt hp.le
      have hsne : Real.sqrt (1 + (muRoot m) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hsne]; linarith
    · ring
  have hbessel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) ^ 2 ≤ ‖u‖ ^ 2 := fun N => by
    let p := ∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) • e k
    have hnn : 0 ≤ ‖u - p‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hnn
    have hup : @inner ℝ H01B _ u p = ∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) ^ 2 := by
      change @inner ℝ H01B _ u (∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) • e k) = _
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right (F := H01B), real_inner_comm (e k) u, sq]
    have hpp : ‖p‖ ^ 2 = ∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change @inner ℝ H01B _ (∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) • e k)
        (∑ k ∈ Finset.range N, (@inner ℝ H01B _ (e k) u) • e k) = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [real_inner_smul_left (F := H01B), inner_sum]
      simp_rw [real_inner_smul_right (F := H01B), orthonormal_iff_ite.mp he_ortho]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte, sq]
    linarith
  have hsum : Summable (fun k : ℕ => (@inner ℝ H01B _ (e k) u) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hbessel
  have hlim_abs : Tendsto (fun k : ℕ => |@inner ℝ H01B _ (e k) u|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => Real.sqrt ((@inner ℝ H01B _ (e k) u) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h0
  refine squeeze_zero (fun k => mul_nonneg (muRoot_pos k).le (abs_nonneg _)) (fun k => ?_) hlim_abs
  have hip : @inner ℝ H01B _ (e k) u = Real.sqrt (1 + (muRoot k) ^ 2) * @inner ℝ L2B _ u.val (ψRad k) := by
    change @inner ℝ H01B _ ((Real.sqrt (1 + (muRoot k) ^ 2))⁻¹ • H01B.mk (ψRad k) (ψRad_mem_inH01 k)) u = _
    rw [real_inner_smul_left (F := H01B), H01B.inner_eq, H01B.mk_val, ψRad_eigen_eq k u.val u.mem, real_inner_comm (ψRad k) u.val]
    have hp : 0 < 1 + (muRoot k) ^ 2 := by positivity
    have hsne : Real.sqrt (1 + (muRoot k) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hsne]
    rw [Real.sq_sqrt hp.le]
  rw [hip, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have hle : muRoot k ≤ Real.sqrt (1 + (muRoot k) ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (muRoot_pos k).le]
    exact Real.sqrt_le_sqrt (by linarith)
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Construction of the lacunary counterexample `v ∈ H₀¹(B5) ∩ L⁶(B5)` whose single-mode jumps
have `L⁶` norm `≥ 1` along a subsequence! -/
private lemma exists_counterexample_H01_L6 :
    ∃ (v : H01B) (K : ℕ → ℕ),
      StrictMono K ∧
      MemLp (v.val : EN 5 → ℝ) (ENNReal.ofReal 6) μB ∧
      ∀ n : ℕ, (1 : ℝ≥0∞) ≤
        eLpNorm (fun x : EN 5 => (@inner ℝ L2B _ v.val (ψRad (K n))) * (ψRad (K n) : EN 5 → ℝ) x)
          (ENNReal.ofReal 6) μB := by
  obtain ⟨kMin, hkMin⟩ := exists_kMin_vH01_inner_ge
  let c₀ : ℝ := Real.sqrt ω4 / 32
  have hc₀ : 0 < c₀ := by dsimp [c₀]; have := ω4_pos; positivity
  let C6 : ℝ := 1 / (5 * 12 ^ 6 * ω4 ^ 2)
  have hC6 : 0 < C6 := by dsimp [C6]; have := ω4_pos; positivity
  have hsumm_half : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) := by
    simpa [one_div] using summable_geometric_two
  have htsum_half : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n = 2 := by
    simpa [one_div] using tsum_geometric_two
  -- Helper: given `n`, a minimum index `kLow`, a minimum `muLow`, and partial sum `S : H01B`, find next index `k`!
  have hpick : ∀ (n : ℕ) (kLow : ℕ) (muLow : ℝ) (S : H01B),
      ∃ k : ℕ, kMin ≤ k ∧ kLow < k ∧ muLow < muRoot k ∧
        ((2 : ℝ) ^ (6 * n) / ((c₀ / 2) ^ 6 * C6)) + 1 ≤ muRoot k ∧
        muRoot k * |@inner ℝ L2B _ S.val (ψRad k)| < (c₀ / 4) * (2 : ℝ)⁻¹ ^ n := by
    intro n kLow muLow S
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp muRoot_tendsto)
      (max (muLow + 1) (((2 : ℝ) ^ (6 * n) / ((c₀ / 2) ^ 6 * C6)) + 1)))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (bessel_decay_H01 S))
      ((c₀ / 4) * (2 : ℝ)⁻¹ ^ n) (by positivity)
    let k := max (max kMin (kLow + 1)) (max N₁ N₂)
    have hk_min : kMin ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hk_low : kLow < k := lt_of_lt_of_le (Nat.lt_succ_self kLow) ((le_max_right _ _).trans (le_max_left _ _))
    have hk_N1 : N₁ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hk_N2 : N₂ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have hmu1 := hN₁ k hk_N1
    have hbes := hN₂ k hk_N2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (muRoot_pos k).le (abs_nonneg _))] at hbes
    exact ⟨k, hk_min, hk_low, lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hmu1),
      (le_max_right _ _).trans hmu1, hbes⟩
  -- Build `K : ℕ → ℕ` alongside partial sums `S : ℕ → H01B` by recursion!
  let step : ∀ n : ℕ, (Fin n → ℕ) × H01B → (Fin (n + 1) → ℕ) × H01B := fun n p =>
    let kLow : ℕ := if h : 0 < n then p.1 ⟨n - 1, by omega⟩ else 0
    let muLow : ℝ := if h : 0 < n then (4 * CL2v / c₀) * muRoot (p.1 ⟨n - 1, by omega⟩) else 0
    let k := (hpick n kLow muLow p.2).choose
    (Fin.snoc p.1 k, p.2 + ((2 : ℝ)⁻¹ ^ n) • vH01 k)
  let seq : ∀ n : ℕ, (Fin n → ℕ) × H01B := Nat.rec (Fin.elim0, 0) step
  let K : ℕ → ℕ := fun n => (seq (n + 1)).1 (Fin.last n)
  have hcoh : ∀ (n : ℕ) (i : Fin n), (seq n).1 i = K i.1 := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      refine Fin.lastCases rfl (fun i' => by simp only [seq, step, Fin.snoc_castSucc]; exact ih i') i
  have hS_eq : ∀ n : ℕ, (seq n).2 = ∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹ ^ m) • vH01 (K m) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp [seq, step, K, Fin.snoc_last]
  have hK_spec : ∀ n : ℕ,
      kMin ≤ K n ∧
      (∀ (h : 0 < n), K (n - 1) < K n ∧ (4 * CL2v / c₀) * muRoot (K (n - 1)) < muRoot (K n)) ∧
      ((2 : ℝ) ^ (6 * n) / ((c₀ / 2) ^ 6 * C6)) + 1 ≤ muRoot (K n) ∧
      muRoot (K n) * |@inner ℝ L2B _ ((seq n).2).val (ψRad (K n))| < (c₀ / 4) * (2 : ℝ)⁻¹ ^ n := by
    intro n
    have hsp := (hpick n (if h : 0 < n then (seq n).1 ⟨n - 1, by omega⟩ else 0)
      (if h : 0 < n then (4 * CL2v / c₀) * muRoot ((seq n).1 ⟨n - 1, by omega⟩) else 0) (seq n).2).choose_spec
    have hKe : K n = (hpick n (if h : 0 < n then (seq n).1 ⟨n - 1, by omega⟩ else 0)
      (if h : 0 < n then (4 * CL2v / c₀) * muRoot ((seq n).1 ⟨n - 1, by omega⟩) else 0) (seq n).2).choose := by
      simp [K, seq, step, Fin.snoc_last]
    rw [← hKe] at hsp
    refine ⟨hsp.1, fun hn => ?_, hsp.2.2.2.1, hsp.2.2.2.2⟩
    have h1 := hsp.2.1; have h2 := hsp.2.2.1
    rw [dif_pos hn, hcoh n ⟨n - 1, by omega⟩] at h1 h2
    exact ⟨h1, h2⟩
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ fun n => ((hK_spec (n + 1)).2.1 (Nat.succ_pos n)).1
  -- Convergence of `v := ∑' n, (2 : ℝ)⁻¹ ^ n • vH01 (K n)` in `H01B`!
  have hsumm_H01 : Summable (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n) • vH01 (K n)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ n * CH1v)
      (hsumm_half.mul_right CH1v) fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (vH01_norm_le (K n)) (by positivity)
  let v : H01B := ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ n) • vH01 (K n)
  -- `v.val ∈ L⁶(B5)` because the pointwise series `∑' n, (2 : ℝ)⁻¹ ^ n * vTest (K n) x` converges uniformly to a bounded continuous function!
  have hv_L6 : MemLp (v.val : EN 5 → ℝ) (ENNReal.ofReal 6) μB := by
    let vFun : EN 5 → ℝ := fun x => ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * vTest (K n) x
    have hbound_pt : ∀ (n : ℕ) (x : EN 5), ‖(2 : ℝ)⁻¹ ^ n * vTest (K n) x‖ ≤ 16 * (2 : ℝ)⁻¹ ^ n := fun n x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hμ1 : 1 ≤ muRoot (K n) := (muRoot_gt_one (K n)).le
      have h16 : |vTest (K n) x| ≤ 16 := (abs_vTest_le (K n) x).trans (div_le_self (by norm_num) hμ1)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n]
    have hvFun_cont : Continuous vFun :=
      continuous_tsum (fun n => continuous_const.mul (vTest_isTestFunOn (K n)).1.continuous)
        (hsumm_half.mul_left 16) hbound_pt
    have hvFun_bd : ∀ x : EN 5, ‖vFun x‖ ≤ 32 := fun x => by
      calc ‖vFun x‖ ≤ ∑' n : ℕ, ‖(2 : ℝ)⁻¹ ^ n * vTest (K n) x‖ :=
            norm_tsum_le_tsum_norm ((hsumm_half.mul_left 16).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound_pt n x))
        _ ≤ ∑' n : ℕ, 16 * (2 : ℝ)⁻¹ ^ n :=
            Summable.tsum_le_tsum (fun n => hbound_pt n x)
              ((hsumm_half.mul_left 16).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound_pt n x))
              (hsumm_half.mul_left 16)
        _ = 16 * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := tsum_mul_left
        _ = 32 := by rw [htsum_half]; norm_num
    have hvFun_L2 : MemLp vFun 2 μB := MemLp.of_bound hvFun_cont.aestronglyMeasurable 32 (ae_of_all _ hvFun_bd)
    have hvFun_L6 : MemLp vFun (ENNReal.ofReal 6) μB :=
      MemLp.of_bound hvFun_cont.aestronglyMeasurable 32 (ae_of_all _ hvFun_bd)
    -- Show `v.val = hvFun_L2.toLp vFun` by comparing partial sums in `L²(B5)`!
    let valCLM : H01B →L[ℝ] L2B :=
      LinearMap.mkContinuous { toFun := H01B.val, map_add' := H01B.val_add, map_smul' := H01B.val_smul } 1
        (fun u => by simp only [one_mul]; exact H01B.val_norm_le u)
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val)
        atTop (𝓝 v.val) := by
      have h1 := (valCLM.continuous.tendsto v).comp hsumm_H01.hasSum.tendsto_sum_nat
      refine h1.congr fun N => ?_
      change valCLM (∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • vH01 (K n)) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_; rw [map_smul]; rfl
    have hlim2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val)
        atTop (𝓝 (hvFun_L2.toLp vFun)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeom : Tendsto (fun N : ℕ => (32 * Real.sqrt ((volume : Measure (EN 5)).real B5) + 1) * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)).const_mul _
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
      have hsum_ae_all : ∀ N : ℕ, ((∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val : L2B) : EN 5 → ℝ) =ᵐ[μB]
          fun x => ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x := by
        intro N
        induction N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 μB).mono fun x hx => by simpa using hx
        | succ m ih =>
          rw [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range m, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val)
              (((2 : ℝ)⁻¹ ^ m) • (vH01 (K m)).val), ih,
            Lp.coeFn_smul ((2 : ℝ)⁻¹ ^ m) (vH01 (K m)).val,
            vH01_val_coeFn (K m)] with x ha h1 hsm hv
          rw [ha, Pi.add_apply, h1, hsm, Pi.smul_apply, smul_eq_mul, hv, Finset.sum_range_succ]
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hsum_ae := hsum_ae_all N
      have hpt_err : ∀ x : EN 5, |(∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) - vFun x| ≤ 32 * (2 : ℝ)⁻¹ ^ N := fun x => by
        have hhs : HasSum (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * vTest (K n) x) (vFun x) :=
          ((hsumm_half.mul_left 16).of_norm_bounded fun n => hbound_pt n x).hasSum
        have htail : HasSum (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + N) * vTest (K (m + N)) x)
            (vFun x - ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) :=
          (hasSum_nat_add_iff' N).mpr hhs
        have hnorm_tail : ‖vFun x - ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x‖ ≤ 32 * (2 : ℝ)⁻¹ ^ N := by
          rw [← htail.tsum_eq]
          have hsumm_t : Summable (fun m : ℕ => 16 * (2 : ℝ)⁻¹ ^ (m + N)) := by
            have : (fun m : ℕ => 16 * (2 : ℝ)⁻¹ ^ (m + N)) = fun m => (16 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ m := by
              ext m; rw [pow_add]; ring
            rw [this]; exact hsumm_half.mul_left _
          calc ‖∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N) * vTest (K (m + N)) x‖
              ≤ ∑' m : ℕ, ‖(2 : ℝ)⁻¹ ^ (m + N) * vTest (K (m + N)) x‖ :=
                norm_tsum_le_tsum_norm (hsumm_t.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound_pt (m + N) x))
            _ ≤ ∑' m : ℕ, 16 * (2 : ℝ)⁻¹ ^ (m + N) :=
                Summable.tsum_le_tsum (fun m => hbound_pt (m + N) x)
                  (hsumm_t.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound_pt (m + N) x)) hsumm_t
            _ = (16 * (2 : ℝ)⁻¹ ^ N) * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := by
                have : (fun m : ℕ => 16 * (2 : ℝ)⁻¹ ^ (m + N)) = fun m => (16 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ m := by
                  ext m; rw [pow_add]; ring
                rw [this, tsum_mul_left]
            _ = 32 * (2 : ℝ)⁻¹ ^ N := by rw [htsum_half]; ring
        rwa [Real.norm_eq_abs, abs_sub_comm] at hnorm_tail
      have hsq : ‖(∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) - hvFun_L2.toLp vFun‖ ^ 2 ≤
          (32 * Real.sqrt ((volume : Measure (EN 5)).real B5) * (2 : ℝ)⁻¹ ^ N) ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        have hae_sub : (fun x => (((∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) - hvFun_L2.toLp vFun : L2B) : EN 5 → ℝ) x ^ 2) =ᵐ[μB]
            fun x => ((∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) - vFun x) ^ 2 := by
          filter_upwards [Lp.coeFn_sub (∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) (hvFun_L2.toLp vFun),
            hsum_ae, hvFun_L2.coeFn_toLp] with x hs h1 h2
          rw [hs, Pi.sub_apply, h1, h2]
        rw [integral_congr_ae hae_sub]
        have hiL : IntegrableOn (fun x => ((∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) - vFun x) ^ 2) B5 volume :=
          ((Lp.memLp ((∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) - hvFun_L2.toLp vFun)).integrable_sq).congr hae_sub
        calc ∫ x in B5, ((∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) - vFun x) ^ 2
            ≤ ∫ x in B5, (32 * (2 : ℝ)⁻¹ ^ N) ^ 2 :=
              integral_mono_ae hiL (integrableOn_const (hs := B5_vol_lt_top.ne)) (ae_of_all _ fun x => by
                dsimp only; rw [← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg ((∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * vTest (K n) x) - vFun x),
                  show (0 : ℝ) ≤ 32 * (2 : ℝ)⁻¹ ^ N by positivity]) (hpt_err x))
          _ = (volume : Measure (EN 5)).real B5 * (32 * (2 : ℝ)⁻¹ ^ N) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
          _ = (32 * Real.sqrt ((volume : Measure (EN 5)).real B5) * (2 : ℝ)⁻¹ ^ N) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Measure.real, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
      have hle_n : ‖(∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) - hvFun_L2.toLp vFun‖ ≤
          32 * Real.sqrt ((volume : Measure (EN 5)).real B5) * (2 : ℝ)⁻¹ ^ N := by
        nlinarith [norm_nonneg ((∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ n) • (vH01 (K n)).val) - hvFun_L2.toLp vFun),
          show (0 : ℝ) ≤ 32 * Real.sqrt ((volume : Measure (EN 5)).real B5) * (2 : ℝ)⁻¹ ^ N by positivity]
      have hN_lt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN_lt
      calc _ ≤ 32 * Real.sqrt ((volume : Measure (EN 5)).real B5) * (2 : ℝ)⁻¹ ^ N := hle_n
        _ < (32 * Real.sqrt ((volume : Measure (EN 5)).real B5) + 1) * (2 : ℝ)⁻¹ ^ N := by
            have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
            nlinarith
        _ < ε := hN_lt
    have hv_eq : v.val = hvFun_L2.toLp vFun := tendsto_nhds_unique hlim1 hlim2
    exact hvFun_L6.ae_eq (hv_eq ▸ hvFun_L2.coeFn_toLp.symm)
  -- Lower bound `⟨v.val, ψRad (K n)⟩ ≥ (c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n)` for every `n : ℕ`!
  refine ⟨v, K, hK_strict, hv_L6, fun n => ?_⟩
  have hinner_ge : (c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) ≤ @inner ℝ L2B _ v.val (ψRad (K n)) := by
    let valCLM : H01B →L[ℝ] L2B :=
      LinearMap.mkContinuous { toFun := H01B.val, map_add' := H01B.val_add, map_smul' := H01B.val_smul } 1
        (fun u => by simp only [one_mul]; exact H01B.val_norm_le u)
    have hhs_L2 : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹ ^ m) • (vH01 (K m)).val) v.val := by
      have := valCLM.hasSum hsumm_H01.hasSum
      exact this.congr_fun fun m => by change valCLM (((2 : ℝ)⁻¹ ^ m) • vH01 (K m)) = _; rw [map_smul]
    have hhs_ip : HasSum (fun m : ℕ => (2 : ℝ)⁻¹ ^ m * @inner ℝ L2B _ (vH01 (K m)).val (ψRad (K n)))
        (@inner ℝ L2B _ v.val (ψRad (K n))) := by
      rw [real_inner_comm (ψRad (K n)) v.val]
      exact ((innerSL ℝ (ψRad (K n))).hasSum hhs_L2).congr_fun fun m => by
        change (2 : ℝ)⁻¹ ^ m * @inner ℝ L2B _ (vH01 (K m)).val (ψRad (K n)) =
          @inner ℝ L2B _ (ψRad (K n)) (((2 : ℝ)⁻¹ ^ m) • (vH01 (K m)).val)
        rw [real_inner_smul_right, real_inner_comm (ψRad (K n)) (vH01 (K m)).val]
    -- Split `HasSum` into `< n`, `= n`, and `> n`!
    have htail_hs : HasSum (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + (n + 1)) * @inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n)))
        (@inner ℝ L2B _ v.val (ψRad (K n)) - ∑ m ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ m * @inner ℝ L2B _ (vH01 (K m)).val (ψRad (K n))) :=
      (hasSum_nat_add_iff' (n + 1)).mpr hhs_ip
    have htail_bd : |@inner ℝ L2B _ v.val (ψRad (K n)) -
        ∑ m ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ m * @inner ℝ L2B _ (vH01 (K m)).val (ψRad (K n))| ≤
        (CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ n := by
      rw [← htail_hs.tsum_eq, ← Real.norm_eq_abs]
      have hpt_t : ∀ m : ℕ, ‖(2 : ℝ)⁻¹ ^ (m + (n + 1)) * @inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))‖ ≤
          ((CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ (n + 1)) * (2 : ℝ)⁻¹ ^ m := fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hip_le : |@inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))| ≤ CL2v / muRoot (K (n + 1)) := by
          calc |@inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))|
              ≤ ‖(vH01 (K (m + (n + 1)))).val‖ * ‖ψRad (K n)‖ := abs_real_inner_le_norm _ _
            _ = ‖(vH01 (K (m + (n + 1)))).val‖ := by rw [ψRad_norm, mul_one]
            _ ≤ CL2v / muRoot (K (m + (n + 1))) := vH01_val_norm_le _
            _ ≤ CL2v / muRoot (K (n + 1)) := div_le_div_of_nonneg_left CL2v_pos.le (muRoot_pos _)
                (muRoot_strictMono.monotone (hK_strict.monotone (Nat.le_add_left (n + 1) m)))
        calc (2 : ℝ)⁻¹ ^ (m + (n + 1)) * |@inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))|
            ≤ (2 : ℝ)⁻¹ ^ (m + (n + 1)) * (CL2v / muRoot (K (n + 1))) :=
              mul_le_mul_of_nonneg_left hip_le (by positivity)
          _ = ((CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ (n + 1)) * (2 : ℝ)⁻¹ ^ m := by rw [pow_add]; ring
      have hsumm_g : Summable (fun m : ℕ => ((CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ (n + 1)) * (2 : ℝ)⁻¹ ^ m) :=
        hsumm_half.mul_left _
      calc ‖∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + (n + 1)) * @inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))‖
          ≤ ∑' m : ℕ, ‖(2 : ℝ)⁻¹ ^ (m + (n + 1)) * @inner ℝ L2B _ (vH01 (K (m + (n + 1)))).val (ψRad (K n))‖ :=
            norm_tsum_le_tsum_norm (hsumm_g.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_t)
        _ ≤ ∑' m : ℕ, ((CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ (n + 1)) * (2 : ℝ)⁻¹ ^ m :=
            Summable.tsum_le_tsum hpt_t (hsumm_g.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_t) hsumm_g
        _ = ((CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ (n + 1)) * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := tsum_mul_left
        _ = (CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ n := by rw [htsum_half, pow_succ]; ring
    have htail_small : (CL2v / muRoot (K (n + 1))) * (2 : ℝ)⁻¹ ^ n < (c₀ / 4) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) := by
      have hgrow := ((hK_spec (n + 1)).2.1 (Nat.succ_pos n)).2
      simp only [Nat.add_sub_cancel] at hgrow
      have hdiv : CL2v / muRoot (K (n + 1)) < (c₀ / 4) / muRoot (K n) := by
        rw [div_lt_div_iff₀ (muRoot_pos _) (muRoot_pos _)]
        have h1' : (4 * CL2v * muRoot (K n)) / c₀ < muRoot (K (n + 1)) := by
          linarith [hgrow, show (4 * CL2v / c₀) * muRoot (K n) = (4 * CL2v * muRoot (K n)) / c₀ by ring]
        have h1 : 4 * CL2v * muRoot (K n) < muRoot (K (n + 1)) * c₀ := (div_lt_iff₀ hc₀).mp h1'
        linarith
      have hmul := mul_lt_mul_of_pos_right hdiv (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)
      linarith [show (c₀ / 4) / muRoot (K n) * (2 : ℝ)⁻¹ ^ n = (c₀ / 4) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) by ring]
    have hpref_eq : ∑ m ∈ Finset.range n, (2 : ℝ)⁻¹ ^ m * @inner ℝ L2B _ (vH01 (K m)).val (ψRad (K n)) =
        @inner ℝ L2B _ ((seq n).2).val (ψRad (K n)) := by
      rw [hS_eq n]
      have hval_sum : (∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹ ^ m) • vH01 (K m)).val =
          ∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹ ^ m) • (vH01 (K m)).val := by
        change valCLM (∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹ ^ m) • vH01 (K m)) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_; rw [map_smul]; rfl
      rw [hval_sum, sum_inner]
      exact Finset.sum_congr rfl fun m _ => (real_inner_smul_left _ _ _).symm
    have hpref_small : |@inner ℝ L2B _ ((seq n).2).val (ψRad (K n))| < (c₀ / 4) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) := by
      have hbes := (hK_spec n).2.2.2
      rw [lt_div_iff₀ (muRoot_pos _)]; linarith
    have hdiag_ge : c₀ * (2 : ℝ)⁻¹ ^ n / muRoot (K n) ≤
        (2 : ℝ)⁻¹ ^ n * @inner ℝ L2B _ (vH01 (K n)).val (ψRad (K n)) := by
      have hd := hkMin (K n) (hK_spec n).1
      have hmul := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
      linarith [show (2 : ℝ)⁻¹ ^ n * (c₀ / muRoot (K n)) = c₀ * (2 : ℝ)⁻¹ ^ n / muRoot (K n) by ring]
    rw [Finset.sum_range_succ, hpref_eq] at htail_bd
    have hsum_c : (c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) + (c₀ / 4) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) +
        (c₀ / 4) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) = c₀ * (2 : ℝ)⁻¹ ^ n / muRoot (K n) := by ring
    linarith only [hsum_c, (abs_le.mp htail_bd).1, (abs_lt.mp hpref_small).1, htail_small, hdiag_ge]
  refine one_le_eLpNorm6_smul_ψRad (K n) (@inner ℝ L2B _ v.val (ψRad (K n))) ?_
  have hμKn := muRoot_pos (K n)
  have hpos_rhs : 0 ≤ (c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n) := by positivity
  have hpow6 : ((c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n)) ^ 6 ≤ (@inner ℝ L2B _ v.val (ψRad (K n))) ^ 6 :=
    pow_le_pow_left₀ hpos_rhs hinner_ge 6
  have hmu_big := (hK_spec n).2.2.1
  have hcalc : ((c₀ / 2) * (2 : ℝ)⁻¹ ^ n / muRoot (K n)) ^ 6 * C6 * (muRoot (K n)) ^ 7 =
      ((c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n)) * muRoot (K n) := by
    have h2p : ((2 : ℝ)⁻¹ ^ n) ^ 6 = ((2 : ℝ) ^ (6 * n))⁻¹ := by
      rw [← pow_mul, mul_comm, inv_pow]
    rw [div_pow, mul_pow, h2p]
    have hμne : muRoot (K n) ≠ 0 := hμKn.ne'
    have h2ne : (2 : ℝ) ^ (6 * n) ≠ 0 := by positivity
    field_simp [hμne, h2ne]
  have h1_le : 1 ≤ ((c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n)) * muRoot (K n) := by
    have hden_pos : 0 < (c₀ / 2) ^ 6 * C6 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmu_big (by positivity : 0 ≤ (c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n))
    have heq : (c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n) * ((2 : ℝ) ^ (6 * n) / ((c₀ / 2) ^ 6 * C6) + 1) =
        1 + (c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n) := by
      have h2ne : (2 : ℝ) ^ (6 * n) ≠ 0 := by positivity
      field_simp [hden_pos.ne', h2ne]
    linarith [show (0 : ℝ) ≤ (c₀ / 2) ^ 6 * C6 / (2 : ℝ) ^ (6 * n) by positivity]
  have hmono := mul_le_mul_of_nonneg_right hpow6 (mul_nonneg hC6.le (pow_nonneg hμKn.le 7))
  have hreassoc : ∀ a : ℝ, a * (C6 * (muRoot (K n)) ^ 7) = a * C6 * (muRoot (K n)) ^ 7 := fun _ => by ring
  rw [hreassoc, hreassoc, hcalc] at hmono
  change 1 ≤ (@inner ℝ L2B _ v.val (ψRad (K n))) ^ 6 * C6 * (muRoot (K n)) ^ 7
  linarith only [h1_le, hmono]

end OMA.P_mo_455034

/-- Disproof of MathOverflow 455034: on the smooth 5D unit ball `B5 ⊂ ℝ⁵` with `m = 2`, `p = 6`
(satisfying `5(6 - 2)/(2·6) = 5/3 ≤ 2`), there exist a Dirichlet Laplacian eigensystem `(lam, ω)`
and a function `v ∈ H₀¹(B5) ∩ L⁶(B5)` such that `P_n v` does NOT converge to `v` in `L⁶(B5)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455034.main) := by
  intro hMain
  obtain ⟨lam, ω, hEig, hHasRad⟩ := OMA.P_mo_455034.exists_dirichletEigensystem_B5
  obtain ⟨v, K, hK_strict, hv_L6, hJump⟩ := OMA.P_mo_455034.exists_counterexample_H01_L6
  have hLim := hMain 5 2 6 OMA.P_mo_455034.B5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    OMA.P_mo_455034.isBoundedCmDomain_B5 lam ω hEig v.val v.mem hv_L6
  choose j hj using fun n : ℕ => hHasRad (K n)
  have hj_inj : Function.Injective j := by
    intro n₁ n₂ heq
    have hψ_eq : OMA.P_mo_455034.ψRad (K n₁) = OMA.P_mo_455034.ψRad (K n₂) := by
      rw [← hj n₁, ← hj n₂, heq]
    by_contra hne
    have hK_ne : K n₁ ≠ K n₂ := hK_strict.injective.ne hne
    have h0 := orthonormal_iff_ite.mp OMA.P_mo_455034.ψRad_orthonormal (K n₁) (K n₂)
    rw [if_neg hK_ne, hψ_eq, real_inner_self_eq_norm_sq, OMA.P_mo_455034.ψRad_norm, one_pow] at h0
    norm_num at h0
  have hj_tendsto : Tendsto j atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hfin : (j ⁻¹' Set.Iio b).Finite := (Set.finite_Iio b).preimage hj_inj.injOn
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra hlt; push Not at hlt
    have hle : n ≤ N := hN hlt
    omega
  have hLim_j : Tendsto (fun n : ℕ =>
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB) atTop (𝓝 0) :=
    hLim.comp hj_tendsto
  have hLim_j1 : Tendsto (fun n : ℕ =>
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB) atTop (𝓝 0) :=
    hLim.comp ((tendsto_add_atTop_nat 1).comp hj_tendsto)
  have hLim_sum : Tendsto (fun n : ℕ =>
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB +
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB) atTop (𝓝 (0 + 0)) :=
    hLim_j1.add hLim_j
  rw [add_zero] at hLim_sum
  -- By the `L⁶` triangle inequality, `1 ≤ eLpNorm (P_{j n + 1} v - P_{j n} v) ≤ sum → 0`, contradiction!
  have h1_le_sum : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB +
      eLpNorm (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        (ENNReal.ofReal 6) OMA.P_mo_455034.μB := fun n => by
    have hdiff_L2 : OMA.S_mo_455034.eigenProj ω (j n + 1) v.val - OMA.S_mo_455034.eigenProj ω (j n) v.val =
        (@inner ℝ OMA.P_mo_455034.L2B _ v.val (OMA.P_mo_455034.ψRad (K n))) • OMA.P_mo_455034.ψRad (K n) := by
      unfold OMA.S_mo_455034.eigenProj
      rw [Finset.sum_range_succ, add_sub_cancel_left, hj n]
    have hae_diff : (fun x : OMA.S_mo_455034.EN 5 =>
          (@inner ℝ OMA.P_mo_455034.L2B _ v.val (OMA.P_mo_455034.ψRad (K n))) * (OMA.P_mo_455034.ψRad (K n) : OMA.S_mo_455034.EN 5 → ℝ) x) =ᵐ[OMA.P_mo_455034.μB]
        fun x => ((OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x) -
          ((OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x) := by
      have h1 := Lp.coeFn_sub (OMA.S_mo_455034.eigenProj ω (j n + 1) v.val) (OMA.S_mo_455034.eigenProj ω (j n) v.val)
      rw [hdiff_L2] at h1
      filter_upwards [h1, Lp.coeFn_smul (@inner ℝ OMA.P_mo_455034.L2B _ v.val (OMA.P_mo_455034.ψRad (K n)))
        (OMA.P_mo_455034.ψRad (K n))] with x hs hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul] at hs
      rw [hs, Pi.sub_apply]; ring
    have hm1 : AEStronglyMeasurable (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        OMA.P_mo_455034.μB :=
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
    have hm2 : AEStronglyMeasurable (fun x : OMA.S_mo_455034.EN 5 =>
        (OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x)
        OMA.P_mo_455034.μB :=
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
    calc (1 : ℝ≥0∞) ≤ eLpNorm (fun x => (@inner ℝ OMA.P_mo_455034.L2B _ v.val (OMA.P_mo_455034.ψRad (K n))) *
            (OMA.P_mo_455034.ψRad (K n) : OMA.S_mo_455034.EN 5 → ℝ) x) (ENNReal.ofReal 6) OMA.P_mo_455034.μB := hJump n
      _ = eLpNorm (fun x =>
            ((OMA.S_mo_455034.eigenProj ω (j n + 1) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x) -
            ((OMA.S_mo_455034.eigenProj ω (j n) v.val : OMA.S_mo_455034.EN 5 → ℝ) x - (v.val : OMA.S_mo_455034.EN 5 → ℝ) x))
            (ENNReal.ofReal 6) OMA.P_mo_455034.μB := eLpNorm_congr_ae hae_diff
      _ ≤ _ := eLpNorm_sub_le hm1 hm2 (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have h1_le_0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hLim_sum h1_le_sum
  exact absurd h1_le_0 (by norm_num)
