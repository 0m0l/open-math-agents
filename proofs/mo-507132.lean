import OMAStatements.S_mo_507132

open OMA.S_mo_507132

namespace OMA.P_mo_507132

open Metric Set Topology Filter MeasureTheory
open scoped ContDiff Manifold

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere2 := ↥(Metric.sphere (0 : E3) 1)

/-! ### Part 1: Analytic Brouwer fixed point theorem on the unit closed ball in `E4` -/

private lemma norm_sq_eq_inner (x : E4) : ‖x‖ ^ 2 = inner ℝ x x := by
  rw [real_inner_self_eq_norm_sq]

private lemma exists_smooth_approx_on_closedBall (G : E4 → E4)
    (hG : ContinuousOn G (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : E4 → E4, ContDiff ℝ ∞ P ∧ ∀ x ∈ closedBall (0 : E4) 1, ‖P x - G x‖ < ε := by
  let B := closedBall (0 : E4) 1
  let A : Subalgebra ℝ C(B, ℝ) :=
    { carrier := { f | ∃ F : E4 → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : B, F x.1 = f x }
      mul_mem' := by
        rintro f g ⟨F, hF, hFf⟩ ⟨H, hH, hHg⟩
        exact ⟨fun x => F x * H x, hF.mul hH, fun x => by simp [hFf x, hHg x]⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := by
        rintro f g ⟨F, hF, hFf⟩ ⟨H, hH, hHg⟩
        exact ⟨fun x => F x + H x, hF.add hH, fun x => by simp [hFf x, hHg x]⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hcoord : ∃ i : Fin 4, x.1 i ≠ y.1 i := by
      by_contra hall
      push_neg at hall
      exact hne (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hcoord
    let coord : E4 → ℝ := fun v => v i
    have hcoord_cd : ContDiff ℝ ∞ coord :=
      ((ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap).contDiff
    let fc : C(B, ℝ) := ⟨fun z => coord z.1, hcoord_cd.continuous.comp continuous_subtype_val⟩
    exact ⟨fc, ⟨fc, ⟨coord, hcoord_cd, fun _ => rfl⟩, rfl⟩, hi⟩
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  have happrox : ∀ i : Fin 4, ∃ P_i : E4 → ℝ, ContDiff ℝ ∞ P_i ∧
      ∀ x ∈ B, |P_i x - G x i| < ε / 4 := by
    intro i
    let gi : C(B, ℝ) := ⟨fun x => G x.1 i,
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp
        (continuousOn_iff_continuous_restrict.mp hG)⟩
    have hmem : gi ∈ (A.topologicalClosure : Set C(B, ℝ)) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep gi
    rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    obtain ⟨f, ⟨P_i, hP_cd, hPf⟩, hfdist⟩ := hmem (ε / 4) (by linarith)
    refine ⟨P_i, hP_cd, fun x hx => ?_⟩
    have h1 : dist (gi ⟨x, hx⟩) (f ⟨x, hx⟩) ≤ dist gi f := ContinuousMap.dist_apply_le_dist _
    rw [Real.dist_eq, ← hPf ⟨x, hx⟩, abs_sub_comm] at h1
    exact lt_of_le_of_lt h1 hfdist
  choose Pi hPi_cd hPi_bound using happrox
  let P : E4 → E4 := fun x => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => Pi i x)
  have hP_cd : ContDiff ℝ ∞ P :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr hPi_cd)
  refine ⟨P, hP_cd, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 4, ‖P x i - G x i‖ ^ 2) < ε ^ 2 := by
    have hterm : ∀ i : Fin 4, ‖P x i - G x i‖ ^ 2 < (ε / 4) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos (by linarith : 0 < ε / 4)]
      have hpxi : P x i = Pi i x := rfl
      rw [hpxi]
      exact hPi_bound i x hx
    calc
      ∑ i : Fin 4, ‖P x i - G x i‖ ^ 2 < ∑ _i : Fin 4, (ε / 4) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
      _ = 4 * (ε / 4) ^ 2 := by simp
      _ = ε ^ 2 / 4 := by ring
      _ < ε ^ 2 := by nlinarith
  exact (Real.sqrt_lt' hε).mpr hsum

private lemma ray_retraction_of_smooth_no_fixed_point (P : E4 → E4) (hP_cd : ContDiff ℝ ∞ P)
    (hP_ball : ∀ x ∈ closedBall (0 : E4) 1, ‖P x‖ < 1)
    (hP_ne : ∀ x ∈ closedBall (0 : E4) 1, P x ≠ x) :
    ∃ g : E4 → E4,
      ContDiffOn ℝ ∞ g { x | ‖P x‖ < 1 ∧ P x ≠ x } ∧
      (∀ x ∈ ({ x | ‖P x‖ < 1 ∧ P x ≠ x } : Set E4), ‖g x‖ = 1) ∧
      (∀ x ∈ sphere (0 : E4) 1, g x = x) := by
  let U : Set E4 := { x | ‖P x‖ < 1 ∧ P x ≠ x }
  let v : E4 → E4 := fun x => x - P x
  let Δ : E4 → ℝ := fun x => (inner ℝ (P x) (v x)) ^ 2 + ‖v x‖ ^ 2 * (1 - ‖P x‖ ^ 2)
  let t : E4 → ℝ := fun x => (-inner ℝ (P x) (v x) + Real.sqrt (Δ x)) / ‖v x‖ ^ 2
  let g : E4 → E4 := fun x => P x + t x • v x
  have hv_cd : ContDiff ℝ ∞ v := contDiff_id.sub hP_cd
  have hP_sq_cd : ContDiff ℝ ∞ (fun x => ‖P x‖ ^ 2) := by
    simp_rw [norm_sq_eq_inner]
    exact hP_cd.inner ℝ hP_cd
  have hv_sq_cd : ContDiff ℝ ∞ (fun x => ‖v x‖ ^ 2) := by
    simp_rw [norm_sq_eq_inner]
    exact hv_cd.inner ℝ hv_cd
  have hinner_cd : ContDiff ℝ ∞ (fun x => inner ℝ (P x) (v x)) := hP_cd.inner ℝ hv_cd
  have hΔ_cd : ContDiff ℝ ∞ Δ :=
    (hinner_cd.pow 2).add (hv_sq_cd.mul (contDiff_const.sub hP_sq_cd))
  have hΔ_pos : ∀ x ∈ U, 0 < Δ x := by
    intro x ⟨hx1, hx2⟩
    have hv_pos : 0 < ‖v x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx2.symm))
    have h1 : 0 < 1 - ‖P x‖ ^ 2 := by nlinarith [norm_nonneg (P x)]
    have h2 : 0 ≤ (inner ℝ (P x) (v x)) ^ 2 := sq_nonneg _
    dsimp [Δ]
    nlinarith
  have hv_sq_ne : ∀ x ∈ U, ‖v x‖ ^ 2 ≠ 0 := by
    intro x ⟨_, hx2⟩
    exact pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hx2.symm)).ne'
  have hg_cd : ContDiffOn ℝ ∞ g U := by
    intro x hx
    have hsqrt : ContDiffAt ℝ ∞ (fun y => Real.sqrt (Δ y)) x :=
      (hΔ_cd.contDiffAt).sqrt (hΔ_pos x hx).ne'
    have hnum : ContDiffAt ℝ ∞ (fun y => -inner ℝ (P y) (v y) + Real.sqrt (Δ y)) x :=
      (hinner_cd.contDiffAt.neg).add hsqrt
    have ht_at : ContDiffAt ℝ ∞ t x := hnum.div hv_sq_cd.contDiffAt (hv_sq_ne x hx)
    exact ((hP_cd.contDiffAt.add (ht_at.smul hv_cd.contDiffAt))).contDiffWithinAt
  have hquad : ∀ x ∈ U, ‖v x‖ ^ 2 * (t x) ^ 2 + 2 * inner ℝ (P x) (v x) * t x + (‖P x‖ ^ 2 - 1) = 0 := by
    intro x hx
    have hv_ne := hv_sq_ne x hx
    have hΔ_sq : Real.sqrt (Δ x) ^ 2 = Δ x := Real.sq_sqrt (hΔ_pos x hx).le
    have ht_mul : ‖v x‖ ^ 2 * t x = -inner ℝ (P x) (v x) + Real.sqrt (Δ x) := by
      dsimp [t]; exact mul_div_cancel₀ _ hv_ne
    have h1 : (‖v x‖ ^ 2 * t x + inner ℝ (P x) (v x)) ^ 2 = Δ x := by
      rw [ht_mul]; ring_nf; rw [hΔ_sq]
    have h2 : ‖v x‖ ^ 2 * (‖v x‖ ^ 2 * (t x) ^ 2 + 2 * inner ℝ (P x) (v x) * t x + (‖P x‖ ^ 2 - 1)) = 0 := by
      dsimp [Δ] at h1; linarith
    exact (mul_eq_zero.mp h2).resolve_left hv_ne
  have hg_norm : ∀ x ∈ U, ‖g x‖ = 1 := by
    intro x hx
    have hquad_x := hquad x hx
    have hsq : ‖g x‖ ^ 2 = 1 := by
      dsimp [g]
      rw [norm_sq_eq_inner, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left]
      simp only [RCLike.conj_to_real, ← norm_sq_eq_inner]
      have hcomm : inner ℝ (v x) (P x) = inner ℝ (P x) (v x) := real_inner_comm _ _
      rw [hcomm]
      linarith [hquad_x]
    have hgnn : 0 ≤ ‖g x‖ := norm_nonneg _
    nlinarith
  have hg_sphere : ∀ x ∈ sphere (0 : E4) 1, g x = x := by
    intro x hx
    have hxs : ‖x‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hx
    have hxB : x ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall hx
    have hxU : x ∈ U := ⟨hP_ball x hxB, hP_ne x hxB⟩
    have hv_pos : 0 < ‖v x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxU.2.symm))
    have hx_eq : P x + (1 : ℝ) • v x = x := by simp [v]
    have h1_quad : ‖v x‖ ^ 2 * (1 : ℝ) ^ 2 + 2 * inner ℝ (P x) (v x) * 1 + (‖P x‖ ^ 2 - 1) = 0 := by
      have hsq1 : ‖P x + (1 : ℝ) • v x‖ ^ 2 = 1 := by rw [hx_eq, hxs, one_pow]
      rw [norm_sq_eq_inner, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left] at hsq1
      simp only [RCLike.conj_to_real, one_mul, mul_one, ← norm_sq_eq_inner] at hsq1
      linarith [hsq1, real_inner_comm (v x) (P x)]
    have htx_pos : 0 < t x := by
      have h1P : 0 < 1 - ‖P x‖ ^ 2 := by nlinarith [norm_nonneg (P x), hP_ball x hxB]
      have hlt : |inner ℝ (P x) (v x)| < Real.sqrt (Δ x) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        dsimp [Δ]
        nlinarith
      have hnum_pos : 0 < -inner ℝ (P x) (v x) + Real.sqrt (Δ x) := by
        linarith [neg_le_abs (inner ℝ (P x) (v x)), le_abs_self (inner ℝ (P x) (v x))]
      exact div_pos hnum_pos hv_pos
    have ht_quad : ‖v x‖ ^ 2 * (t x) ^ 2 + 2 * inner ℝ (P x) (v x) * t x + (‖P x‖ ^ 2 - 1) = 0 :=
      hquad x hxU
    have hdiff : (t x - 1) * (‖v x‖ ^ 2 * (t x + 1) + 2 * inner ℝ (P x) (v x)) = 0 := by
      linarith
    have hsum_pos : ‖v x‖ ^ 2 * (t x + 1) + 2 * inner ℝ (P x) (v x) ≠ 0 := by
      have h1 : ‖v x‖ ^ 2 + 2 * inner ℝ (P x) (v x) = 1 - ‖P x‖ ^ 2 := by linarith
      have h2 : 0 < 1 - ‖P x‖ ^ 2 := by nlinarith [norm_nonneg (P x), hP_ball x hxB]
      nlinarith
    have htx1 : t x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_pos)
    dsimp [g]
    rw [htx1, one_smul]
    simp [v]
  exact ⟨g, hg_cd, hg_norm, hg_sphere⟩

private lemma det_fderiv_eq_zero_of_norm_eq_one (g : E4 → E4) (U : Set E4) (hU : IsOpen U)
    (hg_cd : ContDiffOn ℝ ∞ g U) (hg_norm : ∀ x ∈ U, ‖g x‖ = 1)
    {x : E4} (hx : x ∈ U) : (fderiv ℝ g x).det = 0 := by
  have hg_at : ContDiffAt ℝ ∞ g x := hg_cd.contDiffAt (hU.mem_nhds hx)
  have hderiv : HasFDerivAt g (fderiv ℝ g x) x := (hg_at.differentiableAt (by simp)).hasFDerivAt
  have hconst : (fun y => inner ℝ (g y) (g y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [real_inner_self_eq_norm_sq, hg_norm y hy, one_pow]
  have hfderiv_inner : HasFDerivAt (fun y => inner ℝ (g y) (g y)) (0 : E4 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have hfderiv_inner2 := hderiv.inner ℝ hderiv
  have heq := hfderiv_inner.unique hfderiv_inner2
  have horth : ∀ v : E4, inner ℝ (g x) (fderiv ℝ g x v) = 0 := by
    intro v
    have hv := congr_arg (fun f : E4 →L[ℝ] ℝ => f v) heq
    simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at hv
    have hcomm : inner ℝ (g x) (fderiv ℝ g x v) = inner ℝ (fderiv ℝ g x v) (g x) :=
      real_inner_comm _ _
    linarith
  have hnot_surj : ¬ Function.Surjective (fderiv ℝ g x : E4 →ₗ[ℝ] E4) := by
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (g x)
    have h0 : inner ℝ (g x) (g x) = 0 := by
      have h := horth v
      change inner ℝ (g x) ((fderiv ℝ g x : E4 →ₗ[ℝ] E4) v) = 0 at h
      rwa [hv] at h
    rw [real_inner_self_eq_norm_sq, hg_norm x hx, one_pow] at h0
    norm_num at h0
  have hker : LinearMap.ker (fderiv ℝ g x : E4 →ₗ[ℝ] E4) ≠ ⊥ := by
    intro hbot
    exact hnot_surj ((LinearMap.injective_iff_surjective).mp (LinearMap.ker_eq_bot.mp hbot))
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker

private lemma clm_isUnit_one_add_of_norm_lt_one (B : E4 →L[ℝ] E4) (hB : ‖B‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ E4 + B) := by
  have h1 : ContinuousLinearMap.id ℝ E4 + B = 1 - (-B) := by ext; simp
  rw [h1]
  have hB' : ‖-B‖ < 1 := by simpa using hB
  exact (Units.oneSub (-B) hB').isUnit

private noncomputable def clmEquivOfIsUnit (A : E4 →L[ℝ] E4) (hA : IsUnit A) : E4 ≃L[ℝ] E4 :=
  let u := hA.unit
  { toLinearMap := A
    invFun := u⁻¹.1
    left_inv := fun x => by
      change u⁻¹.1 (A x) = x
      rw [← hA.unit_spec]
      change (↑u⁻¹ * ↑u : E4 →L[ℝ] E4) x = (1 : E4 →L[ℝ] E4) x
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    right_inv := fun x => by
      change A (u⁻¹.1 x) = x
      rw [← hA.unit_spec]
      change (↑u * ↑u⁻¹ : E4 →L[ℝ] E4) x = (1 : E4 →L[ℝ] E4) x
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    continuous_toFun := A.continuous
    continuous_invFun := u⁻¹.1.continuous }

private lemma brouwer_closedBall_one
    (G : E4 → E4) (hG_cont : ContinuousOn G (closedBall 0 1))
    (hG_maps : ∀ x ∈ closedBall (0 : E4) 1, G x ∈ closedBall (0 : E4) 1) :
    ∃ x ∈ closedBall (0 : E4) 1, G x = x := by
  by_contra h_no
  push_neg at h_no
  have hB_ne : (closedBall (0 : E4) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hdiff_cont : ContinuousOn (fun x => ‖G x - x‖) (closedBall 0 1) :=
    (hG_cont.sub continuousOn_id).norm
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    (isCompact_closedBall (0 : E4) 1).exists_isMinOn hB_ne hdiff_cont
  let δ : ℝ := ‖G xmin - xmin‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (h_no xmin hxmin_mem))
  have hδ_le : ∀ x ∈ closedBall (0 : E4) 1, δ ≤ ‖G x - x‖ := fun x hx => hxmin_min hx
  let η : ℝ := min (1 / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  let G₁ : E4 → E4 := fun x => (1 - η) • G x
  have hG₁_cont : ContinuousOn G₁ (closedBall 0 1) := hG_cont.const_smul (1 - η)
  obtain ⟨P, hP_cd, hP_approx⟩ :=
    exists_smooth_approx_on_closedBall G₁ hG₁_cont (half_pos (lt_min hη_pos (half_pos hδ_pos)))
  have hP_ball : ∀ x ∈ closedBall (0 : E4) 1, ‖P x‖ < 1 := by
    intro x hx
    have hGx : ‖G x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hG_maps x hx
    have hG₁x : ‖G₁ x‖ ≤ 1 - η := by
      dsimp [G₁]
      have h1η : 0 ≤ 1 - η := by linarith [min_le_left (1 / 2) (δ / 4)]
      rw [norm_smul, Real.norm_of_nonneg h1η]
      nlinarith
    have hPG₁ : ‖P x - G₁ x‖ < η / 2 :=
      lt_of_lt_of_le (hP_approx x hx) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    calc ‖P x‖ = ‖(P x - G₁ x) + G₁ x‖ := by abel_nf
      _ ≤ ‖P x - G₁ x‖ + ‖G₁ x‖ := norm_add_le _ _
      _ < η / 2 + (1 - η) := by linarith
      _ < 1 := by linarith
  have hP_ne : ∀ x ∈ closedBall (0 : E4) 1, P x ≠ x := by
    intro x hx hPx
    have hGx : ‖G x‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hG_maps x hx
    have hPG₁ : ‖P x - G₁ x‖ < δ / 4 :=
      lt_of_lt_of_le (hP_approx x hx) (by linarith [min_le_right η (δ / 2)])
    have h1 : ‖G₁ x - x‖ = ‖(G x - x) - η • G x‖ := by
      dsimp [G₁]; rw [sub_smul, one_smul]; abel_nf
    have h2 : δ - η ≤ ‖G₁ x - x‖ := by
      rw [h1]
      have hnorm : ‖η • G x‖ ≤ η := by
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; nlinarith
      have hsub := norm_sub_norm_le (G x - x) (η • G x)
      linarith [hδ_le x hx]
    have h3 : ‖P x - x‖ = 0 := by rw [hPx, sub_self, norm_zero]
    have h4 : ‖G₁ x - x‖ ≤ ‖P x - G₁ x‖ + ‖P x - x‖ := by
      calc ‖G₁ x - x‖ = ‖-(P x - G₁ x) + (P x - x)‖ := by abel_nf
        _ ≤ ‖-(P x - G₁ x)‖ + ‖P x - x‖ := norm_add_le _ _
        _ = ‖P x - G₁ x‖ + ‖P x - x‖ := by rw [norm_neg]
    have hη_le : η ≤ δ / 4 := min_le_right _ _
    linarith
  obtain ⟨g, hg_cd, hg_norm, hg_sphere⟩ :=
    ray_retraction_of_smooth_no_fixed_point P hP_cd hP_ball hP_ne
  let U : Set E4 := { x | ‖P x‖ < 1 ∧ P x ≠ x }
  have hU_open : IsOpen U :=
    (isOpen_lt hP_cd.continuous.norm continuous_const).inter
      (isClosed_eq hP_cd.continuous continuous_id).isOpen_compl
  have hBU : closedBall (0 : E4) 1 ⊆ U := fun x hx => ⟨hP_ball x hx, hP_ne x hx⟩
  have hfd_cont : ContinuousOn (fun x => fderiv ℝ g x) U :=
    (hg_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono Subset.rfl
  obtain ⟨xmax, _, hxmax_max⟩ :=
    (isCompact_closedBall (0 : E4) 1).exists_isMaxOn hB_ne ((hfd_cont.mono hBU).norm)
  let M : ℝ := max 1 ‖fderiv ℝ g xmax‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : ∀ x ∈ closedBall (0 : E4) 1, ‖fderiv ℝ g x‖ ≤ M :=
    fun x hx => le_trans (hxmax_max hx) (le_max_right _ _)
  let δ₀ : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let f : ℝ → E4 → E4 := fun t x => (1 - t) • x + t • g x
  have hf_cd : ∀ t, ContDiffOn ℝ ∞ (f t) U := fun t =>
    (contDiffOn_id.const_smul (1 - t)).add (hg_cd.const_smul t)
  have hf_fderiv : ∀ t, ∀ x ∈ U,
      HasFDerivAt (f t) ((1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x) x := by
    intro t x hx
    have hg_at : ContDiffAt ℝ ∞ g x := hg_cd.contDiffAt (hU_open.mem_nhds hx)
    exact ((hasFDerivAt_id x).const_smul (1 - t)).add
      ((hg_at.differentiableAt (by simp)).hasFDerivAt.const_smul t)
  have hg_lip : ∀ x ∈ closedBall (0 : E4) 1, ∀ y ∈ closedBall (0 : E4) 1,
      ‖g x - g y‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : E4) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hg_cd.contDiffAt (hU_open.mem_nhds (hBU hz))).differentiableAt (by simp))
      hM_ge hy hx
  have hf_inj : ∀ t ∈ Set.Ico 0 δ₀, InjOn (f t) (closedBall 0 1) := by
    intro t ⟨ht0, htδ⟩ x hx y hy hxy
    have ht_lt : t < 1 / (2 * (M + 1)) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hsub : (1 - t) • (x - y) = t • (g y - g x) := by
      dsimp [f] at hxy
      rw [smul_sub, smul_sub]
      calc (1 - t) • x - (1 - t) • y = ((1 - t) • x + t • g x - t • g x) - ((1 - t) • y + t • g y - t • g y) := by abel
        _ = t • g y - t • g x := by rw [hxy]; abel
    have hnorm : (1 - t) * ‖x - y‖ ≤ t * M * ‖x - y‖ := by
      have h1 : ‖(1 - t) • (x - y)‖ = (1 - t) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [min_le_left (1 / 2) (1 / (2 * (M + 1)))])]
      have h2 : ‖t • (g y - g x)‖ ≤ t * M * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hg_lip y hy x hx) ht0
      rw [hsub] at h1
      linarith
    have hcoeff : t * M < 1 - t := by
      have ht_le : t < 1 / (M + 1) := lt_of_lt_of_le ht_lt (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      have hmul : t * (M + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht_le
      linarith
    by_contra hxy_ne
    have hn_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
    nlinarith
  have hf_unit : ∀ s ∈ Set.Ico 0 δ₀, ∀ x ∈ closedBall (0 : E4) 1,
      IsUnit ((1 - s) • ContinuousLinearMap.id ℝ E4 + s • fderiv ℝ g x) := by
    intro s ⟨hs0, hsδ⟩ x hx
    have heq : (1 - s) • ContinuousLinearMap.id ℝ E4 + s • fderiv ℝ g x =
        ContinuousLinearMap.id ℝ E4 + s • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E4) := by
      ext v; simp [sub_smul, smul_sub]; abel
    rw [heq]
    apply clm_isUnit_one_add_of_norm_lt_one
    have hnorm_diff : ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ M + 1 :=
      le_trans (norm_sub_le _ _) (add_le_add (hM_ge x hx) (ContinuousLinearMap.norm_id_le))
    have hs_lt : s < 1 / (2 * (M + 1)) := lt_of_lt_of_le hsδ (min_le_right _ _)
    calc ‖s • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E4)‖
        = s * ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ s * (M + 1) := mul_le_mul_of_nonneg_left hnorm_diff hs0
      _ < (1 / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hs_lt (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hf_image_ball : ∀ t ∈ Set.Ico 0 δ₀, f t '' ball (0 : E4) 1 = ball (0 : E4) 1 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (by norm_num))
    have hsub : f t '' ball (0 : E4) 1 ⊆ ball (0 : E4) 1 := by
      rintro y ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff] at hx ⊢
      have hxB : x ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.mpr hx.le
      calc ‖f t x‖ = ‖(1 - t) • x + t • g x‖ := rfl
        _ ≤ ‖(1 - t) • x‖ + ‖t • g x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖g x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ = (1 - t) * ‖x‖ + t := by rw [hg_norm x (hBU hxB), mul_one]
        _ < (1 - t) * 1 + t := by nlinarith
        _ = 1 := by ring
    have hopen : IsOpen (f t '' ball (0 : E4) 1) := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨x, hx, rfl⟩
      have hxB : x ∈ closedBall (0 : E4) 1 := ball_subset_closedBall hx
      have hft_at : ContDiffAt ℝ ∞ (f t) x := (hf_cd t).contDiffAt (hU_open.mem_nhds (hBU hxB))
      let Df := (1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x
      let DfE : E4 ≃L[ℝ] E4 := clmEquivOfIsUnit Df (hf_unit t ht x hxB)
      have hDfE : (DfE : E4 →L[ℝ] E4) = Df := rfl
      have hfd' : HasFDerivAt (f t) (DfE : E4 →L[ℝ] E4) x := by
        rw [hDfE]; exact hf_fderiv t x (hBU hxB)
      let φ := hft_at.toOpenPartialHomeomorph (f t) hfd' (by simp)
      have hxs : x ∈ φ.source ∩ ball (0 : E4) 1 :=
        ⟨hft_at.mem_toOpenPartialHomeomorph_source hfd' (by simp), hx⟩
      have himg_open : IsOpen (φ '' (φ.source ∩ ball (0 : E4) 1)) :=
        (φ.isOpen_image_iff_of_subset_source inter_subset_left).mpr (φ.open_source.inter isOpen_ball)
      refine mem_nhds_iff.mpr ⟨φ '' (φ.source ∩ ball (0 : E4) 1), ?_, himg_open, ?_⟩
      · rintro z ⟨w, hw, rfl⟩
        exact ⟨w, hw.2, rfl⟩
      · exact ⟨x, hxs, rfl⟩
    have hclosed_in_ball : IsClosed (((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' ball (0 : E4) 1)) := by
      have hcomp : IsClosed (f t '' closedBall (0 : E4) 1) :=
        ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
          ((hf_cd t).continuousOn.mono hBU)).isClosed
      have heq : (f t '' ball (0 : E4) 1) = (f t '' closedBall (0 : E4) 1) ∩ ball (0 : E4) 1 := by
        apply Subset.antisymm
        · exact subset_inter (image_mono ball_subset_closedBall) hsub
        · rintro y ⟨⟨x, hxB, rfl⟩, hy_ball⟩
          refine ⟨x, ?_, rfl⟩
          rw [mem_ball_zero_iff]
          rw [mem_closedBall_zero_iff] at hxB
          by_contra hx_not
          have hx_norm : ‖x‖ = 1 := le_antisymm hxB (not_lt.mp hx_not)
          have hxs : x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr hx_norm
          have hfx : f t x = x := by
            dsimp [f]; rw [hg_sphere x hxs, ← add_smul]; simp
          rw [hfx, mem_ball_zero_iff] at hy_ball
          linarith
      have hpre : ((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' ball (0 : E4) 1) =
          ((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' closedBall (0 : E4) 1) := by
        rw [heq]; ext ⟨y, hy⟩; simp [hy]
      rw [hpre]
      exact hcomp.preimage continuous_subtype_val
    have hopen_in_ball : IsOpen (((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' ball (0 : E4) 1)) :=
      hopen.preimage continuous_subtype_val
    have hne_in_ball : (((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' ball (0 : E4) 1)).Nonempty := by
      have h0b : (0 : E4) ∈ ball (0 : E4) 1 := mem_ball_self zero_lt_one
      have hf0b : f t 0 ∈ ball (0 : E4) 1 := hsub ⟨0, h0b, rfl⟩
      exact ⟨⟨f t 0, hf0b⟩, ⟨0, h0b, rfl⟩⟩
    haveI : PreconnectedSpace (ball (0 : E4) 1) :=
      Subtype.preconnectedSpace (convex_ball (0 : E4) 1).isPreconnected
    have huniv := isClopen_iff.mp ⟨hclosed_in_ball, hopen_in_ball⟩
    have hall : ((↑) : ball (0 : E4) 1 → E4) ⁻¹' (f t '' ball (0 : E4) 1) = Set.univ :=
      huniv.resolve_left hne_in_ball.ne_empty
    apply Subset.antisymm hsub
    intro y hy
    have hy' : (⟨y, hy⟩ : ball (0 : E4) 1) ∈ Set.univ := trivial
    rw [← hall] at hy'
    exact hy'
  have hdet_pos : ∀ t ∈ Set.Ico 0 δ₀, ∀ x ∈ ball (0 : E4) 1,
      0 < (fderiv ℝ (f t) x).det := by
    intro t ht x hx
    have hxB : x ∈ closedBall (0 : E4) 1 := ball_subset_closedBall hx
    let φ : ℝ → ℝ := fun s =>
      ((1 - s) • ContinuousLinearMap.id ℝ E4 + s • fderiv ℝ g x).det
    have hφ_cont : Continuous φ := by
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      have hmat : φ = fun s => Matrix.det (LinearMap.toMatrix b b
          (((1 - s) • ContinuousLinearMap.id ℝ E4 + s • fderiv ℝ g x : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4)) := by
        ext s; exact (LinearMap.det_toMatrix b _).symm
      rw [hmat]
      simp_rw [Matrix.det_apply]
      apply continuous_finset_sum
      intro σ _
      apply Continuous.const_smul
      apply continuous_finset_prod
      intro i _
      have hentry : (fun s => (LinearMap.toMatrix b b
          (((1 - s) • ContinuousLinearMap.id ℝ E4 + s • fderiv ℝ g x : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4)) (σ i) i) =
          fun s => (1 - s) * (LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E4 : E4 →ₗ[ℝ] E4)) (σ i) i +
          s * (LinearMap.toMatrix b b (fderiv ℝ g x : E4 →ₗ[ℝ] E4)) (σ i) i := by
        ext s
        change (LinearMap.toMatrix b b ((1 - s) • LinearMap.id + s • (fderiv ℝ g x : E4 →ₗ[ℝ] E4))) (σ i) i = _
        rw [map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul]
        rfl
      rw [hentry]
      fun_prop
    have hφ_0 : φ 0 = 1 := by
      have h0 : (0 : ℝ) • fderiv ℝ g x = 0 := by ext v; simp
      dsimp [φ]
      rw [sub_zero, one_smul, h0, add_zero]
      change LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) = 1
      exact LinearMap.det_id
    have hφ_ne : ∀ s ∈ Set.Icc 0 t, φ s ≠ 0 := by
      intro s hs
      have hs' : s ∈ Set.Ico 0 δ₀ := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      obtain ⟨u, hu⟩ := hf_unit s hs' x hxB
      have hdet_ne : φ s ≠ 0 := by
        dsimp [φ]
        rw [← hu]
        have h1 : (u.1 : E4 →ₗ[ℝ] E4).comp (u⁻¹.1 : E4 →ₗ[ℝ] E4) = LinearMap.id :=
          LinearMap.ext fun v => congr_arg (fun f : E4 →L[ℝ] E4 => f v) u.val_inv
        have hdet1 : LinearMap.det (u.1 : E4 →ₗ[ℝ] E4) * LinearMap.det (u⁻¹.1 : E4 →ₗ[ℝ] E4) = 1 := by
          rw [← map_mul]; change LinearMap.det ((u.1 : E4 →ₗ[ℝ] E4).comp _) = 1; rw [h1, LinearMap.det_id]
        exact left_ne_zero_of_mul_eq_one hdet1
      exact hdet_ne
    have hφ_t : 0 < φ t := by
      by_contra hle
      push_neg at hle
      obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc' ht.1 hφ_cont.continuousOn ⟨hle, by linarith⟩
      exact hφ_ne s hs hs0
    have heq_deriv : fderiv ℝ (f t) x = (1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x :=
      (hf_fderiv t x (hBU hxB)).fderiv
    rwa [heq_deriv]
  have hvol_eq : ∀ t ∈ Set.Ico 0 δ₀,
      ∫ x in ball (0 : E4) 1, (fderiv ℝ (f t) x).det = volume.real (ball (0 : E4) 1) := by
    intro t ht
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun x hx => (hf_fderiv t x (hBU (ball_subset_closedBall hx))).hasFDerivWithinAt)
      ((hf_inj t ht).mono ball_subset_closedBall) (fun _ => (1 : ℝ))
    rw [hf_image_ball t ht] at hchg
    simp only [smul_eq_mul, mul_one, setIntegral_const] at hchg
    rw [hchg]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hpos := hdet_pos t ht x hx
    dsimp only
    rw [(hf_fderiv t x (hBU (ball_subset_closedBall hx))).fderiv] at hpos ⊢
    exact (abs_of_pos hpos).symm
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ g x : E4 →ₗ[ℝ] E4) - 1
  let c : Equiv.Perm (Fin 4) → Finset (Fin 4) → E4 → ℝ := fun σ S x =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ i ∈ Sᶜ, (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ i) i) *
      (∏ i ∈ S, A x (σ i) i)
  have hc_int : ∀ σ S, IntegrableOn (c σ S) (ball (0 : E4) 1) := by
    intro σ S
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 1) ?_).mono_set
      ball_subset_closedBall
    have hA_cont : ∀ i j, ContinuousOn (fun x => A x i j) (closedBall 0 1) := by
      intro i j
      have hcont_fd := hfd_cont.mono hBU
      have hcoord : Continuous (fun L : E4 →L[ℝ] E4 =>
          LinearMap.toMatrix b b (L : E4 →ₗ[ℝ] E4) i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
        have hlin : Continuous (fun L : E4 →L[ℝ] E4 =>
            LinearMap.toMatrix b b (L : E4 →ₗ[ℝ] E4) i j) := by
          simp_rw [LinearMap.toMatrix_apply]
          have h1 : Continuous (fun L : E4 →L[ℝ] E4 => L (b j)) :=
            (ContinuousLinearMap.apply ℝ E4 (b j)).continuous
          exact (b.coord i).continuous_of_finiteDimensional.comp h1
        exact hlin.sub continuous_const
      exact hcoord.comp_continuousOn hcont_fd
    apply ContinuousOn.mul
    · exact continuousOn_const
    · apply continuousOn_finset_prod
      intro i _
      exact hA_cont (σ i) i
  let Q : Polynomial ℝ :=
    ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ Finset.univ.powerset,
      Polynomial.C (∫ x in ball (0 : E4) 1, c σ S x) * Polynomial.X ^ S.card
  have hQ_eval : ∀ t : ℝ,
      Q.eval t = ∫ x in ball (0 : E4) 1,
        ((1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x).det := by
    intro t
    have hdet_eq : ∀ x ∈ ball (0 : E4) 1,
        ((1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x).det =
          ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ Finset.univ.powerset, c σ S x * t ^ S.card := by
      intro x _
      have hm : LinearMap.toMatrix b b
          (((1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • A x := by
        change LinearMap.toMatrix b b
          ((1 - t) • LinearMap.id + t • (fderiv ℝ g x : E4 →ₗ[ℝ] E4)) = 1 + t • A x
        rw [map_add, map_smul, map_smul, LinearMap.toMatrix_id]
        dsimp [A]
        rw [smul_sub, sub_smul, one_smul]
        abel
      dsimp only [ContinuousLinearMap.det]
      rw [← LinearMap.det_toMatrix b, hm, Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro σ _
      have hprod : ∏ i : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ i) i + t * A x (σ i) i) =
          ∑ S ∈ Finset.univ.powerset,
            (∏ i ∈ Sᶜ, (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ i) i) * (∏ i ∈ S, A x (σ i) i) * t ^ S.card := by
        simp_rw [add_comm ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ _) _)]
        rw [Finset.prod_add]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.compl_eq_univ_sdiff]
        ring
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hprod, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro S _
      dsimp [c]
      rw [Units.smul_def, zsmul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_ball hdet_eq]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun S _ => (hc_int σ S).mul_const _))]
    apply Finset.sum_congr rfl
    intro σ _
    rw [integral_finsetSum _ (fun S _ => (hc_int σ S).mul_const _)]
    apply Finset.sum_congr rfl
    intro S _
    rw [integral_mul_const]
  have hQ_const : Q = Polynomial.C (volume.real (ball (0 : E4) 1)) := by
    by_contra hne
    have hsub_ne : Q - Polynomial.C (volume.real (ball (0 : E4) 1)) ≠ 0 := sub_ne_zero.mpr hne
    have hinf : (Set.Ico 0 δ₀).Infinite := Set.Ico_infinite hδ₀_pos
    have hsub_roots : Set.Ico 0 δ₀ ⊆ ↑(Q - Polynomial.C (volume.real (ball (0 : E4) 1))).roots.toFinset := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, hQ_eval t]
      have h1 := hvol_eq t ht
      have h2 : ∫ x in ball (0 : E4) 1,
          ((1 - t) • ContinuousLinearMap.id ℝ E4 + t • fderiv ℝ g x).det =
          ∫ x in ball (0 : E4) 1, (fderiv ℝ (f t) x).det := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        dsimp only
        rw [(hf_fderiv t x (hBU (ball_subset_closedBall hx))).fderiv]
      exact h2.trans h1
    exact (Finset.finite_toSet _).not_infinite (hinf.mono hsub_roots)
  have hQ_one : Q.eval 1 = volume.real (ball (0 : E4) 1) := by
    rw [hQ_const, Polynomial.eval_C]
  have hQ_one_zero : Q.eval 1 = 0 := by
    rw [hQ_eval 1]
    have h0smul : (0 : ℝ) • ContinuousLinearMap.id ℝ E4 = 0 := by ext v; simp
    simp only [sub_self, h0smul, zero_add, one_smul]
    rw [setIntegral_congr_fun measurableSet_ball (fun x hx =>
      det_fderiv_eq_zero_of_norm_eq_one g U hU_open hg_cd hg_norm (hBU (ball_subset_closedBall hx)))]
    simp
  have hvol_pos : 0 < volume.real (ball (0 : E4) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E4) zero_lt_one).ne'
      measure_ball_lt_top.ne
  linarith

private lemma brouwer_closedBall_half
    (G : E4 → E4) (hG_cont : ContinuousOn G (closedBall 0 (1 / 2)))
    (hG_maps : ∀ x ∈ closedBall (0 : E4) (1 / 2), G x ∈ closedBall (0 : E4) (1 / 2)) :
    ∃ x ∈ closedBall (0 : E4) (1 / 2), G x = x := by
  let G' : E4 → E4 := fun x => (2 : ℝ) • G ((1 / 2 : ℝ) • x)
  have hG'_cont : ContinuousOn G' (closedBall 0 1) := by
    dsimp [G']
    refine ContinuousOn.const_smul ?_ (2 : ℝ)
    refine hG_cont.comp (continuousOn_id.const_smul (1 / 2 : ℝ)) (fun x hx => ?_)
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hG'_maps : ∀ x ∈ closedBall (0 : E4) 1, G' x ∈ closedBall (0 : E4) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have hx' : (1 / 2 : ℝ) • x ∈ closedBall (0 : E4) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hGx := hG_maps _ hx'
    rw [mem_closedBall_zero_iff] at hGx
    dsimp [G']
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨y, hyB, hy⟩ := brouwer_closedBall_one G' hG'_cont hG'_maps
  refine ⟨(1 / 2 : ℝ) • y, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hyB ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  · have hy2 := congr_arg (fun z : E4 => (1 / 2 : ℝ) • z) hy
    dsimp [G'] at hy2
    rw [smul_smul] at hy2
    norm_num at hy2
    exact hy2

/-! ### Part 2: The 4-torus `T4 := E4 ⧸ Z4` and its manifold / homotopy properties -/

private def Z4 : AddSubgroup E4 where
  carrier := { v | ∀ i : Fin 4, ∃ k : ℤ, v i = (k : ℝ) }
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    rintro x y hkx hky i
    obtain ⟨a, ha⟩ := hkx i
    obtain ⟨b, hb⟩ := hky i
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro x hkx i
    obtain ⟨a, ha⟩ := hkx i
    exact ⟨-a, by simp [ha]⟩

private lemma Z4_dist_ge_one {x y : E4} (hx : x ∈ Z4) (hy : y ∈ Z4) (hxy : x ≠ y) :
    1 ≤ dist x y := by
  have hcoord : ∃ i : Fin 4, x i ≠ y i := by
    by_contra h
    push_neg at h
    exact hxy (PiLp.ext h)
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hy i
  have hab : a ≠ b := fun h => hi (by simp [ha, hb, h])
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    exact_mod_cast this
  have h2 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) i
  rw [ha, hb] at h2
  exact le_trans h1 h2

private lemma isClosed_Z4 : IsClosed (Z4 : Set E4) := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  have hcauchy : CauchySeq u := hux.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hconst : ∀ n ≥ N, u n = u N := by
    intro n hn
    by_contra hne
    have h1 := Z4_dist_ge_one (hu n) (hu N) hne
    have h2 := hN n hn N le_rfl
    linarith
  have hxN : x = u N := tendsto_nhds_unique hux (tendsto_atTop_of_eventually_const hconst)
  rw [hxN]
  exact hu N

private lemma discreteTopology_Z4 : DiscreteTopology Z4 := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨x, hx⟩
  have heq : ({⟨x, hx⟩} : Set Z4) = ((↑) : Z4 → E4) ⁻¹' Metric.ball x 1 := by
    ext ⟨y, hy⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, Subtype.mk.injEq]
    constructor
    · rintro rfl; simp
    · intro h
      by_contra hne
      have h1 := Z4_dist_ge_one hy hx hne
      linarith
  rw [heq]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

abbrev T4 := E4 ⧸ Z4

noncomputable local instance instNormedAddCommGroupT4 : NormedAddCommGroup T4 :=
  @QuotientAddGroup.instNormedAddCommGroup E4 _ Z4 isClosed_Z4

private lemma compactSpace_T4 : CompactSpace T4 := by
  let K : Set E4 := { v | ∀ i : Fin 4, v i ∈ Set.Icc (0 : ℝ) 1 }
  have hK_compact : IsCompact K := by
    have heq : K = (EuclideanSpace.equiv (Fin 4) ℝ) ⁻¹' (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
      ext v
      simp only [K, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_setOf_eq]
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsurj : (QuotientAddGroup.mk (s := Z4)) '' K = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    let k : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (Int.floor (v i) : ℝ))
    have hk : k ∈ Z4 := fun i => ⟨Int.floor (v i), rfl⟩
    refine ⟨v - k, fun i => ?_, ?_⟩
    · have hk_i : k i = (Int.floor (v i) : ℝ) := rfl
      simp only [PiLp.sub_apply, hk_i, Set.mem_Icc, sub_nonneg, tsub_le_iff_right]
      exact ⟨Int.floor_le (v i), by linarith [Int.lt_floor_add_one (v i)]⟩
    · rw [QuotientAddGroup.eq]
      have heq : -(v - k) + v = k := by abel
      rw [heq]
      exact hk
  rw [← isCompact_univ_iff, ← hsurj]
  exact hK_compact.image continuous_quotient_mk'

private lemma pathConnectedSpace_T4 : PathConnectedSpace T4 :=
  QuotientAddGroup.mk_surjective.pathConnectedSpace continuous_quotient_mk'

private noncomputable def liftSmall (z : T4) : E4 :=
  if h : ‖z‖ < 1 / 4 then Classical.choose (QuotientAddGroup.norm_lt_iff.mp h) else 0

private lemma liftSmall_spec {z : T4} (hz : ‖z‖ < 1 / 4) :
    (liftSmall z : T4) = z ∧ ‖liftSmall z‖ < 1 / 4 := by
  simp only [liftSmall, dif_pos hz]
  exact Classical.choose_spec (QuotientAddGroup.norm_lt_iff.mp hz)

private lemma mk_norm_eq_of_norm_lt_half {v : E4} (hv : ‖v‖ < 1 / 2) :
    ‖(v : T4)‖ = ‖v‖ := by
  apply le_antisymm
  · exact QuotientAddGroup.norm_mk_le_norm
  · rw [QuotientAddGroup.le_norm_iff]
    intro m hm
    have hm_sub : m - v ∈ Z4 := by
      have h1 : -m + v ∈ Z4 := QuotientAddGroup.eq.mp hm
      have h2 : m - v = -(-m + v) := by abel
      rw [h2]
      exact Z4.neg_mem h1
    by_cases hmv : m = v
    · rw [hmv]
    · have h1 : 1 ≤ ‖m - v‖ := by
        simpa [dist_eq_norm] using Z4_dist_ge_one hm_sub (Z4.zero_mem) (sub_ne_zero.mpr hmv)
      have htri : 1 - ‖v‖ ≤ ‖m‖ := by linarith [norm_sub_le m v]
      linarith

private lemma liftSmall_mk_eq {v : E4} (hv : ‖v‖ < 1 / 4) :
    liftSmall (v : T4) = v := by
  have hzn : ‖(v : T4)‖ < 1 / 4 := lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm hv
  obtain ⟨hm_eq, hm_norm⟩ := liftSmall_spec hzn
  have hsub : liftSmall (v : T4) - v ∈ Z4 := by
    have h1 : -liftSmall (v : T4) + v ∈ Z4 := QuotientAddGroup.eq.mp hm_eq
    have h2 : liftSmall (v : T4) - v = -(-liftSmall (v : T4) + v) := by abel
    rw [h2]
    exact Z4.neg_mem h1
  by_contra hne
  have h1 : 1 ≤ ‖liftSmall (v : T4) - v‖ := by
    simpa [dist_eq_norm] using Z4_dist_ge_one hsub Z4.zero_mem (sub_ne_zero.mpr hne)
  have htri : ‖liftSmall (v : T4) - v‖ ≤ ‖liftSmall (v : T4)‖ + ‖v‖ := norm_sub_le _ _
  linarith

private lemma liftSmall_isometry {z₁ z₂ : T4} (h₁ : ‖z₁‖ < 1 / 4) (h₂ : ‖z₂‖ < 1 / 4) :
    dist (liftSmall z₁) (liftSmall z₂) = dist z₁ z₂ := by
  obtain ⟨hm₁, _⟩ := liftSmall_spec h₁
  obtain ⟨hm₂, _⟩ := liftSmall_spec h₂
  rw [dist_eq_norm, dist_eq_norm]
  conv_rhs => rw [← hm₁, ← hm₂]
  have hsub : ‖liftSmall z₁ - liftSmall z₂‖ < 1 / 2 := lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
  change ‖liftSmall z₁ - liftSmall z₂‖ = ‖((liftSmall z₁ - liftSmall z₂ : E4) : T4)‖
  exact (mk_norm_eq_of_norm_lt_half hsub).symm

private noncomputable def t4ChartAt (x₀ : T4) : OpenPartialHomeomorph T4 E4 :=
  let y₀ := Quotient.out x₀
  { toFun := fun x => y₀ + liftSmall (x - x₀)
    invFun := fun v => (v : T4)
    source := Metric.ball x₀ (1 / 4)
    target := Metric.ball y₀ (1 / 4)
    map_source' := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have h := (liftSmall_spec hx).2
      simpa [add_sub_cancel_left] using h
    map_target' := fun v hv => by
      rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
      have hy₀ : (y₀ : T4) = x₀ := Quotient.out_eq x₀
      change ‖(v : T4) - x₀‖ < 1 / 4
      rw [← hy₀]
      exact lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm hv
    left_inv' := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hy₀ : (y₀ : T4) = x₀ := Quotient.out_eq x₀
      change ((y₀ + liftSmall (x - x₀) : E4) : T4) = x
      rw [QuotientAddGroup.mk_add, hy₀, (liftSmall_spec hx).1, add_sub_cancel]
    right_inv' := fun v hv => by
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hy₀ : (y₀ : T4) = x₀ := Quotient.out_eq x₀
      change y₀ + liftSmall ((v : T4) - x₀) = v
      rw [← hy₀]
      have hmk : (v : T4) - (y₀ : T4) = ((v - y₀ : E4) : T4) := rfl
      rw [hmk, liftSmall_mk_eq hv, add_sub_cancel]
    open_source := Metric.isOpen_ball
    open_target := Metric.isOpen_ball
    continuousOn_toFun := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε, hε, fun x' hx' hdist => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx hx'
      rw [dist_add_left]
      rwa [liftSmall_isometry hx' hx, dist_sub_right]
    continuousOn_invFun := continuous_quotient_mk'.continuousOn }

private noncomputable def chartedSpaceT4 : ChartedSpace E4 T4 where
  atlas := Set.range t4ChartAt
  chartAt := t4ChartAt
  mem_chart_source := fun x₀ => Metric.mem_ball_self (by norm_num)
  chart_mem_atlas := fun x₀ => ⟨x₀, rfl⟩

private lemma t4_trans_contDiffOn (x₀ x₁ : T4) :
    ContDiffOn ℝ ∞ ((t4ChartAt x₀).symm ≫ₕ (t4ChartAt x₁))
      ((t4ChartAt x₀).symm ≫ₕ (t4ChartAt x₁)).source := by
  intro v hv
  let φ := (t4ChartAt x₀).symm ≫ₕ (t4ChartAt x₁)
  change v ∈ φ.source at hv
  have hcont : ContinuousOn φ φ.source := φ.continuousOn
  let c : E4 := φ v - v
  have hc_mem : c ∈ Z4 := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change ((φ v - v : E4) : T4) = 0
    have h1 : φ v = (t4ChartAt x₁) ((t4ChartAt x₀).symm v) := rfl
    have hv1 : (t4ChartAt x₀).symm v ∈ (t4ChartAt x₁).source := hv.2
    have hproj : (((t4ChartAt x₁) ((t4ChartAt x₀).symm v) : E4) : T4) =
        ((t4ChartAt x₀).symm v) := (t4ChartAt x₁).left_inv hv1
    have hproj0 : ((t4ChartAt x₀).symm v) = (v : T4) := rfl
    rw [h1]
    change ((_ : E4) : T4) - (v : T4) = 0
    rw [hproj, hproj0, sub_self]
  have hnhds : φ.source ∈ 𝓝 v := φ.open_source.mem_nhds hv
  have hcont_at : ContinuousAt (fun w => φ w - w) v :=
    (hcont.continuousAt hnhds).sub continuousAt_id
  have hball_nhds : { w | ‖(φ w - w) - c‖ < 1 } ∈ 𝓝 v :=
    hcont_at (Metric.ball_mem_nhds c zero_lt_one)
  have heq : φ =ᶠ[𝓝 v] (fun w => w + c) := by
    filter_upwards [hnhds, hball_nhds] with w hw_src hw_ball
    have hw1 : (φ w - w) ∈ Z4 := by
      rw [← QuotientAddGroup.eq_zero_iff]
      have hv1 : (t4ChartAt x₀).symm w ∈ (t4ChartAt x₁).source := hw_src.2
      have hproj : (((t4ChartAt x₁) ((t4ChartAt x₀).symm w) : E4) : T4) =
          ((t4ChartAt x₀).symm w) := (t4ChartAt x₁).left_inv hv1
      change ((φ w - w : E4) : T4) = 0
      change ((_ : E4) : T4) - (w : T4) = 0
      have hproj0 : ((t4ChartAt x₀).symm w) = (w : T4) := rfl
      rw [show φ w = (t4ChartAt x₁) ((t4ChartAt x₀).symm w) from rfl, hproj, hproj0, sub_self]
    have hdiff_mem : (φ w - w) - c ∈ Z4 := Z4.sub_mem hw1 hc_mem
    have hdiff_eq : (φ w - w) - c = 0 := by
      by_contra hne
      have h1 := Z4_dist_ge_one hdiff_mem Z4.zero_mem hne
      rw [dist_zero_right] at h1
      exact not_lt_of_ge h1 hw_ball
    calc φ w = ((φ w - w) - c) + (w + c) := by abel
      _ = 0 + (w + c) := by rw [hdiff_eq]
      _ = w + c := zero_add _
  have hcd : ContDiffAt ℝ ∞ (fun w : E4 => w + c) v := contDiffAt_id.add contDiffAt_const
  exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma isManifold_T4 : @IsManifold ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ T4 _ chartedSpaceT4 := by
  refine @isManifold_of_contDiffOn ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ T4 _ chartedSpaceT4 (fun e e' he he' => ?_)
  change e ∈ Set.range t4ChartAt at he
  change e' ∈ Set.range t4ChartAt at he'
  obtain ⟨x₀, rfl⟩ := he
  obtain ⟨x₁, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, Function.comp_id, Function.id_comp, modelWithCornersSelf_coe_symm,
    preimage_id_eq, id_eq, range_id, inter_univ]
  exact t4_trans_contDiffOn x₀ x₁

/-! ### Part 3: Lifting to universe `u` and verifying `π₁` and `π₂` -/

abbrev M_u := ULift.{_, 0} T4

private noncomputable def uliftChartAt (x₀ : M_u) : OpenPartialHomeomorph M_u E4 :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans (t4ChartAt x₀.down)

private noncomputable def chartedSpaceMu : ChartedSpace E4 M_u where
  atlas := Set.range uliftChartAt
  chartAt := uliftChartAt
  mem_chart_source := fun x₀ => ⟨trivial, Metric.mem_ball_self (by norm_num)⟩
  chart_mem_atlas := fun x₀ => ⟨x₀, rfl⟩

private lemma isManifold_Mu : @IsManifold ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ M_u _ chartedSpaceMu := by
  refine @isManifold_of_contDiffOn ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ M_u _ chartedSpaceMu (fun e e' he he' => ?_)
  change e ∈ Set.range uliftChartAt at he
  change e' ∈ Set.range uliftChartAt at he'
  rcases he with ⟨x₀, rfl⟩
  rcases he' with ⟨x₁, rfl⟩
  simp only [modelWithCornersSelf_coe, Function.comp_id, Function.id_comp, modelWithCornersSelf_coe_symm,
    preimage_id_eq, id_eq, range_id, inter_univ]
  have hsrc : ((uliftChartAt x₀).symm ≫ₕ uliftChartAt x₁).source =
      ((t4ChartAt x₀.down).symm ≫ₕ t4ChartAt x₁.down).source := by
    ext v; simp [uliftChartAt]
  have hfun : ⇑((uliftChartAt x₀).symm ≫ₕ uliftChartAt x₁) =
      ⇑((t4ChartAt x₀.down).symm ≫ₕ t4ChartAt x₁.down) := rfl
  rw [hsrc, hfun]
  exact t4_trans_contDiffOn x₀.down x₁.down

private lemma isCoveringMap_p :
    IsCoveringMap (fun v : E4 => ULift.up ((v : T4))) := by
  have hadd : IsAddQuotientCoveringMap (QuotientAddGroup.mk (s := Z4)) Z4 :=
    @AddSubgroup.isAddQuotientCoveringMap_of_comm E4 _ _ _ Z4 discreteTopology_Z4.isDiscrete
  exact hadd.isCoveringMap.homeomorph_comp Homeomorph.ulift.symm

private lemma nontrivial_fundamentalGroup_Mu :
    Nontrivial (FundamentalGroup M_u (ULift.up (0 : T4))) := by
  let p : E4 → M_u := fun v => ULift.up (v : T4)
  have hcov : IsCoveringMap p := isCoveringMap_p
  let e₁ : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => if i = 0 then 1 else 0)
  have he₁_mem : e₁ ∈ Z4 := fun i => by
    by_cases hi : i = 0
    · exact ⟨1, by simp [e₁, hi]⟩
    · exact ⟨0, by simp [e₁, hi]⟩
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : E4 => v 0) h
    simp [e₁] at h0
  let γ_lift : Path (0 : E4) e₁ :=
    { toFun := fun t => (t : ℝ) • e₁
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  let γ : Path (ULift.up (0 : T4)) (ULift.up (0 : T4)) :=
    { toFun := fun t => p (γ_lift t)
      continuous_toFun := hcov.continuous.comp γ_lift.continuous
      source' := by simp [p, γ_lift]
      target' := by
        change p (γ_lift 1) = ULift.up (0 : T4)
        rw [γ_lift.target]
        dsimp [p]
        congr 1
        exact (QuotientAddGroup.eq_zero_iff e₁).mpr he₁_mem }
  refine ⟨⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), 1, fun h => ?_⟩⟩
  have hmono : hcov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨0, rfl⟩ = ⟨0, rfl⟩ := by
    have h1 : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl (ULift.up (0 : T4)) :=
      congr_arg FundamentalGroup.toPath h
    rw [h1, hcov.monodromy_refl]
    rfl
  have hpe₁ : p e₁ = ULift.up (0 : T4) := by
    dsimp [p]; congr 1; exact (QuotientAddGroup.eq_zero_iff e₁).mpr he₁_mem
  have hmono2 : hcov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨0, rfl⟩ = ⟨e₁, hpe₁⟩ :=
    hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ_lift) (by
      rw [← Path.Homotopic.Quotient.mk_map]
      rfl)
  have hval := congr_arg Subtype.val (hmono2.symm.trans hmono)
  exact he₁_ne hval

private lemma preconnected_boundary_I2 :
    IsPreconnected (Cube.boundary (Fin 2)) := by
  let S : Set (Fin 2 → unitInterval) := Cube.boundary (Fin 2)
  let F (i : Fin 2) (b : unitInterval) : Set (Fin 2 → unitInterval) := { t | t i = b }
  have hF_pc : ∀ i b, IsPreconnected (F i b) := by
    intro i b
    have hhomeo : F i b ≃ₜ unitInterval :=
      { toFun := fun t => t.1 (1 - i)
        invFun := fun s => ⟨fun j => if j = i then b else s, by simp [F]⟩
        left_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext
          funext j
          dsimp [F] at ht
          fin_cases i <;> fin_cases j <;> (dsimp at ht ⊢; try simp [ht])
        right_inv := fun s => by fin_cases i <;> simp
        continuous_toFun := (continuous_apply (1 - i)).comp continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk (continuous_pi fun j => by
          by_cases hj : j = i
          · simp only [hj, ↓reduceIte]; exact continuous_const
          · simp only [hj, ↓reduceIte]; exact continuous_id) (fun _ => by simp [F]) }
    have heq : F i b = (fun s : unitInterval => (hhomeo.symm s).1) '' Set.univ := by
      ext t
      simp only [Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun ht => ⟨hhomeo ⟨t, ht⟩, by simp⟩, fun ⟨s, hs⟩ => by rw [← hs]; exact (hhomeo.symm s).2⟩
    rw [heq]
    exact PreconnectedSpace.isPreconnected_univ.image _
      (continuous_subtype_val.comp hhomeo.symm.continuous).continuousOn
  have hS_eq : S = F 0 0 ∪ F 0 1 ∪ F 1 0 ∪ F 1 1 := by
    ext t
    simp only [S, Cube.boundary, Set.mem_ofPred_eq, Set.mem_union, F, Fin.exists_fin_two]
    tauto
  change IsPreconnected S
  rw [hS_eq]
  have h00 : (fun _ : Fin 2 => (0 : unitInterval)) ∈ F 0 0 ∩ F 1 0 := ⟨rfl, rfl⟩
  have h01 : (fun j : Fin 2 => if j = 0 then (0 : unitInterval) else 1) ∈ F 0 0 ∩ F 1 1 :=
    ⟨rfl, rfl⟩
  have h10 : (fun j : Fin 2 => if j = 0 then (1 : unitInterval) else 0) ∈ F 0 1 ∩ F 1 0 :=
    ⟨rfl, rfl⟩
  have hU1 : IsPreconnected (F 0 0 ∪ F 1 0) :=
    (hF_pc 0 0).union' ⟨_, h00⟩ (hF_pc 1 0)
  have hU2 : IsPreconnected ((F 0 0 ∪ F 1 0) ∪ F 1 1) :=
    hU1.union' ⟨_, ⟨Or.inl h01.1, h01.2⟩⟩ (hF_pc 1 1)
  have hU3 : IsPreconnected (((F 0 0 ∪ F 1 0) ∪ F 1 1) ∪ F 0 1) :=
    hU2.union' ⟨_, ⟨Or.inl (Or.inr h10.2), h10.1⟩⟩ (hF_pc 0 1)
  convert hU3 using 1
  ext t; simp only [Set.mem_union]; tauto

private lemma pi2_Mu_trivial (q : GenLoop (Fin 2) M_u (ULift.up (0 : T4))) :
    GenLoop.Homotopic GenLoop.const q := by
  let p : E4 → M_u := fun v => ULift.up (v : T4)
  have hcov : IsCoveringMap p := isCoveringMap_p
  let H : C(unitInterval × unitInterval, M_u) :=
    ⟨fun ta => q.1 ![ta.1, ta.2], by
      refine q.1.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd⟩
  have H_0 : ∀ a : unitInterval, H (0, a) = p (ContinuousMap.const unitInterval (0 : E4) a) := by
    intro a
    change q.1 ![0, a] = ULift.up (0 : T4)
    exact q.2 ![0, a] ⟨0, Or.inl rfl⟩
  let q_lift_prod := hcov.liftHomotopy H (ContinuousMap.const unitInterval 0) H_0
  let q_lift : C(Fin 2 → unitInterval, E4) :=
    ⟨fun t => q_lift_prod (t 0, t 1),
      q_lift_prod.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have hq_lifts : ∀ t, p (q_lift t) = q.1 t := by
    intro t
    have h1 := congr_fun (hcov.liftHomotopy_lifts H (ContinuousMap.const unitInterval 0) H_0) (t 0, t 1)
    dsimp [q_lift, H] at h1 ⊢
    have hvec : ![t 0, t 1] = t := by
      ext i; fin_cases i <;> rfl
    rw [hvec] at h1
    exact h1
  have hq_bdry : ∀ t ∈ Cube.boundary (Fin 2), q_lift t = 0 := by
    intro t ht
    have h0_mem : (fun _ : Fin 2 => (0 : unitInterval)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
    have h0_val : q_lift (fun _ => 0) = 0 :=
      hcov.liftHomotopy_zero H (ContinuousMap.const unitInterval 0) H_0 0
    have hconst := hcov.constOn_of_comp preconnected_boundary_I2 q_lift.continuous.continuousOn
      (fun t₁ ht₁ t₂ ht₂ => by
        rw [hq_lifts t₁, hq_lifts t₂, q.2 t₁ ht₁, q.2 t₂ ht₂])
      ht h0_mem
    exact hconst.trans h0_val
  let K : ContinuousMap.HomotopyRel (ContinuousMap.const (Fin 2 → unitInterval) (0 : E4)) q_lift
      (Cube.boundary (Fin 2)) :=
    { toFun := fun (s, t) => (s : ℝ) • q_lift t
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul
        (q_lift.continuous.comp continuous_snd)
      map_zero_left := fun _ => zero_smul ℝ _
      map_one_left := fun _ => one_smul ℝ _
      prop' := fun s t ht => by
        dsimp
        rw [hq_bdry t ht, smul_zero] }
  exact ⟨K.compContinuousMap ⟨p, hcov.continuous⟩ |>.cast
    (by ext t; simp [p]) (by ext t; exact congr_arg ULift.down (hq_lifts t))⟩

/-! ### Part 4: Constructing the counterexample map `f : C(Sphere2, M_u)` and closing the disproof -/

private noncomputable def fTilde (w : Sphere2) : E4 :=
  let c : ℝ := 1 / 10
  let x := w.1 0
  let y := w.1 1
  let z := w.1 2
  let φ := max 0 (min 1 (z + 1 / 2))
  c • (EuclideanSpace.equiv (Fin 4) ℝ).symm ![φ * x, φ * y, (1 - φ) * x, (1 - φ) * y]

private lemma fTilde_continuous : Continuous fTilde := by
  have hcoord : ∀ i : Fin 3, Continuous (fun w : Sphere2 => w.1 i) := fun i =>
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp
      continuous_subtype_val
  have hφ : Continuous (fun w : Sphere2 => max (0 : ℝ) (min 1 (w.1 2 + 1 / 2))) :=
    continuous_const.max (continuous_const.min ((hcoord 2).add continuous_const))
  have hvec : Continuous (fun w : Sphere2 =>
      ![max (0 : ℝ) (min 1 (w.1 2 + 1 / 2)) * w.1 0,
        max (0 : ℝ) (min 1 (w.1 2 + 1 / 2)) * w.1 1,
        (1 - max (0 : ℝ) (min 1 (w.1 2 + 1 / 2))) * w.1 0,
        (1 - max (0 : ℝ) (min 1 (w.1 2 + 1 / 2))) * w.1 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hφ.mul (hcoord 0)
    · exact hφ.mul (hcoord 1)
    · exact (continuous_const.sub hφ).mul (hcoord 0)
    · exact (continuous_const.sub hφ).mul (hcoord 1)
  exact (continuous_const (y := (1 / 10 : ℝ))).smul
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hvec)

private lemma fTilde_norm_le (w : Sphere2) : ‖fTilde w‖ ≤ 1 / 10 := by
  have hw1 : ‖w.1‖ = 1 := (mem_sphere_zero_iff_norm).mp w.2
  have hwsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hw1
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hxy : w.1 0 ^ 2 + w.1 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w.1 2)]
  let φ := max (0 : ℝ) (min 1 (w.1 2 + 1 / 2))
  have hφ0 : 0 ≤ φ := le_max_left _ _
  have hφ1 : φ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hφsq : φ ^ 2 + (1 - φ) ^ 2 ≤ 1 := by nlinarith
  dsimp [fTilde]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hnorm : ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![φ * w.1 0, φ * w.1 1, (1 - φ) * w.1 0, (1 - φ) * w.1 1]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_one.mpr
    rw [Fin.sum_univ_four]
    change |φ * w.1 0| ^ 2 + |φ * w.1 1| ^ 2 + |(1 - φ) * w.1 0| ^ 2 + |(1 - φ) * w.1 1| ^ 2 ≤ 1
    simp only [sq_abs]
    nlinarith
  linarith

private noncomputable def pPos (w : E4) (hw : w ∈ closedBall (0 : E4) (1 / 2)) : Sphere2 :=
  let u0 := w 0
  let u1 := w 1
  have hu : u0 ^ 2 + u1 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq : ∑ i : Fin 4, ‖w i‖ ^ 2 ≤ (1 / 2) ^ 2 :=
      (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  let z := Real.sqrt (1 - u0 ^ 2 - u1 ^ 2)
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![u0, u1, z], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    apply Real.sqrt_eq_one.mpr
    rw [Fin.sum_univ_three]
    change |u0| ^ 2 + |u1| ^ 2 + |z| ^ 2 = 1
    simp only [sq_abs]
    dsimp [z]
    rw [Real.sq_sqrt (by linarith)]
    ring⟩

private noncomputable def pNeg (w : E4) (hw : w ∈ closedBall (0 : E4) (1 / 2)) : Sphere2 :=
  let v0 := w 2
  let v1 := w 3
  have hv : v0 ^ 2 + v1 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq : ∑ i : Fin 4, ‖w i‖ ^ 2 ≤ (1 / 2) ^ 2 :=
      (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  let z := -Real.sqrt (1 - v0 ^ 2 - v1 ^ 2)
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![v0, v1, z], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    apply Real.sqrt_eq_one.mpr
    rw [Fin.sum_univ_three]
    change |v0| ^ 2 + |v1| ^ 2 + |z| ^ 2 = 1
    simp only [sq_abs]
    dsimp [z]
    rw [neg_sq, Real.sq_sqrt (by linarith)]
    ring⟩

private lemma pPos_ne_pNeg (w : E4) (hw : w ∈ closedBall (0 : E4) (1 / 2)) :
    pPos w hw ≠ pNeg w hw := by
  intro h
  have hz := congr_arg (fun s : Sphere2 => s.1 2) h
  dsimp [pPos, pNeg] at hz
  have hu : w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq := (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  have hv : w 2 ^ 2 + w 3 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq := (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h1 : 0 < Real.sqrt (1 - w 0 ^ 2 - w 1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt (1 - w 2 ^ 2 - w 3 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  change Real.sqrt (1 - w 0 ^ 2 - w 1 ^ 2) = -Real.sqrt (1 - w 2 ^ 2 - w 3 ^ 2) at hz
  linarith

private lemma fTilde_pPos (w : E4) (hw : w ∈ closedBall (0 : E4) (1 / 2)) :
    fTilde (pPos w hw) = (1 / 10 : ℝ) • (EuclideanSpace.equiv (Fin 4) ℝ).symm ![w 0, w 1, 0, 0] := by
  have hu : w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq := (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  have hz : 1 / 2 ≤ (pPos w hw).1 2 := by
    change 1 / 2 ≤ Real.sqrt (1 - w 0 ^ 2 - w 1 ^ 2)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hφ : max (0 : ℝ) (min 1 ((pPos w hw).1 2 + 1 / 2)) = 1 := by
    have h1 : 1 ≤ (pPos w hw).1 2 + 1 / 2 := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  dsimp [fTilde]
  rw [hφ]
  congr 1
  ext i
  fin_cases i
  · change (1 : ℝ) * w 0 = w 0; ring
  · change (1 : ℝ) * w 1 = w 1; ring
  · change (1 - 1) * (pPos w hw).1 0 = 0; ring
  · change (1 - 1) * (pPos w hw).1 1 = 0; ring

private lemma fTilde_pNeg (w : E4) (hw : w ∈ closedBall (0 : E4) (1 / 2)) :
    fTilde (pNeg w hw) = (1 / 10 : ℝ) • (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 0, w 2, w 3] := by
  have hv : w 2 ^ 2 + w 3 ^ 2 ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at hw
    have hsq := (Real.sqrt_le_iff.mp hw).2
    rw [Fin.sum_univ_four] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hz : (pNeg w hw).1 2 ≤ -(1 / 2) := by
    have hrt : 1 / 2 ≤ Real.sqrt (1 - w 2 ^ 2 - w 3 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    change -Real.sqrt (1 - w 2 ^ 2 - w 3 ^ 2) ≤ -(1 / 2)
    linarith
  have hφ : max (0 : ℝ) (min 1 ((pNeg w hw).1 2 + 1 / 2)) = 0 := by
    have h1 : (pNeg w hw).1 2 + 1 / 2 ≤ 0 := by linarith
    rw [min_eq_right (by linarith), max_eq_left h1]
  dsimp [fTilde]
  rw [hφ]
  congr 1
  ext i
  fin_cases i
  · change 0 * (pNeg w hw).1 0 = 0; ring
  · change 0 * (pNeg w hw).1 1 = 0; ring
  · change (1 - 0) * w 2 = w 2; ring
  · change (1 - 0) * w 3 = w 3; ring

open Classical in
private lemma disproof_body : ¬ (type_of% @OMA.S_mo_507132.main) := by
  intro hmain
  have hcomp : CompactSpace M_u :=
    @Homeomorph.compactSpace T4 M_u _ _ compactSpace_T4 Homeomorph.ulift.symm
  have hpc : PathConnectedSpace M_u := by
    have hpcT4 := pathConnectedSpace_T4
    exact ULift.up_surjective.pathConnectedSpace continuous_uliftUp
  let p₀ : Sphere2 :=
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      apply Real.sqrt_eq_one.mpr
      rw [Fin.sum_univ_three]
      change |(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(1 : ℝ)| ^ 2 = 1
      norm_num⟩
  let f : C(Sphere2, M_u) :=
    ⟨fun w => ULift.up ((fTilde w : T4)),
      continuous_uliftUp.comp (continuous_quotient_mk'.comp fTilde_continuous)⟩
  have hfp : f p₀ = ULift.up (0 : T4) := by
    have hf0 : fTilde p₀ = 0 := by
      ext i
      fin_cases i
      · change (1 / 10 : ℝ) * (_ * 0) = 0; ring
      · change (1 / 10 : ℝ) * (_ * 0) = 0; ring
      · change (1 / 10 : ℝ) * ((1 - _) * 0) = 0; ring
      · change (1 / 10 : ℝ) * ((1 - _) * 0) = 0; ring
    change ULift.up ((fTilde p₀ : T4)) = ULift.up (0 : T4)
    rw [hf0]
    rfl
  have hpi1 : Nontrivial (FundamentalGroup M_u (f p₀)) := by
    rw [hfp]
    exact nontrivial_fundamentalGroup_Mu
  obtain ⟨e, he_emb, _, he_dist⟩ := @hmain M_u inferInstance hcomp hpc chartedSpaceMu isManifold_Mu p₀ f hpi1 (by
    intro q
    refine ⟨GenLoop.const, ?_⟩
    let q' : GenLoop (Fin 2) M_u (ULift.up (0 : T4)) :=
      ⟨q.1, fun t ht => (q.2 t ht).trans hfp⟩
    obtain ⟨H⟩ := pi2_Mu_trivial q'
    exact ⟨{
      toContinuousMap := H.toContinuousMap
      map_zero_left := fun t => (H.apply_zero t).trans hfp.symm
      map_one_left := fun t => H.apply_one t
      prop' := fun s t ht => (H.prop s t ht).trans hfp.symm }⟩) (1 / 40) (by norm_num)
  let eTilde : Sphere2 → E4 := fun w => liftSmall (e w).down
  have he_lt : ∀ w : Sphere2, ‖(e w).down‖ < 1 / 4 := by
    intro w
    have h1 : dist (e w) (ULift.up (0 : T4)) ≤ dist (e w) (f w) + dist (f w) (ULift.up (0 : T4)) :=
      dist_triangle _ _ _
    have h2 : dist (f w) (ULift.up (0 : T4)) ≤ 1 / 10 := by
      change dist ((fTilde w : T4)) (0 : T4) ≤ 1 / 10
      rw [dist_zero_right]
      exact le_trans QuotientAddGroup.norm_mk_le_norm (fTilde_norm_le w)
    have h3 : dist (e w) (f w) < 1 / 40 := he_dist w
    rw [← dist_zero_right]
    change dist (e w) (ULift.up (0 : T4)) < 1 / 4
    linarith
  have heTilde_inj : Function.Injective eTilde := by
    intro w₁ w₂ hw
    apply he_emb.injective
    apply ULift.down_injective
    dsimp [eTilde] at hw
    rw [← (liftSmall_spec (he_lt w₁)).1, ← (liftSmall_spec (he_lt w₂)).1, hw]
  have heTilde_cont : Continuous eTilde := by
    rw [Metric.continuous_iff]
    intro w ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := Metric.continuous_iff.mp he_emb.continuous w ε hε
    refine ⟨δ, hδ, fun w' hw' => ?_⟩
    dsimp [eTilde]
    rw [liftSmall_isometry (he_lt w') (he_lt w)]
    exact hδ_imp w' hw'
  have heTilde_dist : ∀ w : Sphere2, ‖eTilde w - fTilde w‖ < 1 / 40 := by
    intro w
    have hf_lt : ‖(f w).down‖ < 1 / 4 := by
      change ‖(fTilde w : T4)‖ < 1 / 4
      exact lt_of_le_of_lt (le_trans QuotientAddGroup.norm_mk_le_norm (fTilde_norm_le w)) (by norm_num)
    have hf_eq : liftSmall (f w).down = fTilde w :=
      liftSmall_mk_eq (lt_of_le_of_lt (fTilde_norm_le w) (by norm_num))
    rw [← dist_eq_norm, ← hf_eq]
    dsimp [eTilde]
    rw [liftSmall_isometry (he_lt w) hf_lt]
    exact he_dist w
  let G : E4 → E4 := fun w =>
    if hw : w ∈ Metric.closedBall (0 : E4) (1 / 2) then
      let u := eTilde (pPos w hw)
      let v := eTilde (pNeg w hw)
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![w 0 - (u 0 - v 0) * 10, w 1 - (u 1 - v 1) * 10,
          w 2 - (v 2 - u 2) * 10, w 3 - (v 3 - u 3) * 10]
    else 0
  have hG_cont : ContinuousOn G (Metric.closedBall (0 : E4) (1 / 2)) := by
    let B := Metric.closedBall (0 : E4) (1 / 2)
    have hw_c : ∀ j : Fin 4, Continuous (fun w : B => w.1 j) := fun j =>
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp continuous_subtype_val
    have hpPos_cont : Continuous (fun w : B => pPos w.1 w.2) := by
      have hvec : Continuous (fun w : B =>
          ![w.1 0, w.1 1, Real.sqrt (1 - w.1 0 ^ 2 - w.1 1 ^ 2)]) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact hw_c 0
        · exact hw_c 1
        · exact Real.continuous_sqrt.comp ((continuous_const.sub ((hw_c 0).pow 2)).sub ((hw_c 1).pow 2))
      exact Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hvec) _
    have hpNeg_cont : Continuous (fun w : B => pNeg w.1 w.2) := by
      have hvec : Continuous (fun w : B =>
          ![w.1 2, w.1 3, -Real.sqrt (1 - w.1 2 ^ 2 - w.1 3 ^ 2)]) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact hw_c 2
        · exact hw_c 3
        · exact Continuous.neg (Real.continuous_sqrt.comp
            ((continuous_const.sub ((hw_c 2).pow 2)).sub ((hw_c 3).pow 2)))
      exact Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hvec) _
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closedBall (0 : E4) (1 / 2)).domRestrict G = fun w : B =>
        let u := eTilde (pPos w.1 w.2)
        let v := eTilde (pNeg w.1 w.2)
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
          ![w.1 0 - (u 0 - v 0) * 10, w.1 1 - (u 1 - v 1) * 10,
            w.1 2 - (v 2 - u 2) * 10, w.1 3 - (v 3 - u 3) * 10] := by
      ext w i
      change (G w.1) i = _
      dsimp [G]
      rw [dif_pos w.2]
    change Continuous ((closedBall (0 : E4) (1 / 2)).domRestrict G)
    rw [heq]
    have hu_cont : Continuous (fun w : B => eTilde (pPos w.1 w.2)) := heTilde_cont.comp hpPos_cont
    have hv_cont : Continuous (fun w : B => eTilde (pNeg w.1 w.2)) := heTilde_cont.comp hpNeg_cont
    have hu_c : ∀ j : Fin 4, Continuous (fun w : B => (eTilde (pPos w.1 w.2)) j) := fun j =>
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp hu_cont
    have hv_c : ∀ j : Fin 4, Continuous (fun w : B => (eTilde (pNeg w.1 w.2)) j) := fun j =>
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp hv_cont
    have hvec : Continuous (fun w : B =>
        ![w.1 0 - ((eTilde (pPos w.1 w.2)) 0 - (eTilde (pNeg w.1 w.2)) 0) * 10,
          w.1 1 - ((eTilde (pPos w.1 w.2)) 1 - (eTilde (pNeg w.1 w.2)) 1) * 10,
          w.1 2 - ((eTilde (pNeg w.1 w.2)) 2 - (eTilde (pPos w.1 w.2)) 2) * 10,
          w.1 3 - ((eTilde (pNeg w.1 w.2)) 3 - (eTilde (pPos w.1 w.2)) 3) * 10]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (hw_c 0).sub (((hu_c 0).sub (hv_c 0)).mul continuous_const)
      · exact (hw_c 1).sub (((hu_c 1).sub (hv_c 1)).mul continuous_const)
      · exact (hw_c 2).sub (((hv_c 2).sub (hu_c 2)).mul continuous_const)
      · exact (hw_c 3).sub (((hv_c 3).sub (hu_c 3)).mul continuous_const)
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hvec
  have hG_maps : ∀ w ∈ Metric.closedBall (0 : E4) (1 / 2), G w ∈ Metric.closedBall (0 : E4) (1 / 2) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    let u := eTilde (pPos w hw)
    let v := eTilde (pNeg w hw)
    let fp := fTilde (pPos w hw)
    let fn := fTilde (pNeg w hw)
    have hfp_eq := fTilde_pPos w hw
    have hfn_eq := fTilde_pNeg w hw
    let d : E4 := (fp - u) + (v - fn)
    have hd_norm : ‖d‖ < 1 / 20 := by
      have h1 : ‖fp - u‖ < 1 / 40 := by
        simpa [norm_sub_rev] using heTilde_dist (pPos w hw)
      have h2 : ‖v - fn‖ < 1 / 40 := heTilde_dist (pNeg w hw)
      calc ‖d‖ ≤ ‖fp - u‖ + ‖v - fn‖ := norm_add_le _ _
        _ < 1 / 40 + 1 / 40 := add_lt_add h1 h2
        _ = 1 / 20 := by norm_num
    have hGw_norm : ‖G w‖ = 10 * ‖d‖ := by
      have hGw_sq : ‖G w‖ ^ 2 = (10 * ‖d‖) ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hd_nn : 0 ≤ ∑ i : Fin 4, ‖d i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [mul_pow, Real.sq_sqrt hd_nn, Fin.sum_univ_four, Fin.sum_univ_four]
        have hG_eq : G w = (EuclideanSpace.equiv (Fin 4) ℝ).symm
            ![w 0 - (u 0 - v 0) * 10, w 1 - (u 1 - v 1) * 10,
              w 2 - (v 2 - u 2) * 10, w 3 - (v 3 - u 3) * 10] := by
          dsimp [G]; rw [dif_pos hw]
        have hd_c : ∀ i : Fin 4, d i = (fp i - u i) + (v i - fn i) := fun _ => rfl
        have hfp0 : fp 0 = (1 / 10 : ℝ) * w 0 := by dsimp [fp]; rw [hfp_eq]; rfl
        have hfp1 : fp 1 = (1 / 10 : ℝ) * w 1 := by dsimp [fp]; rw [hfp_eq]; rfl
        have hfp2 : fp 2 = 0 := by dsimp [fp]; rw [hfp_eq]; change (1 / 10 : ℝ) * 0 = 0; ring
        have hfp3 : fp 3 = 0 := by dsimp [fp]; rw [hfp_eq]; change (1 / 10 : ℝ) * 0 = 0; ring
        have hfn0 : fn 0 = 0 := by dsimp [fn]; rw [hfn_eq]; change (1 / 10 : ℝ) * 0 = 0; ring
        have hfn1 : fn 1 = 0 := by dsimp [fn]; rw [hfn_eq]; change (1 / 10 : ℝ) * 0 = 0; ring
        have hfn2 : fn 2 = (1 / 10 : ℝ) * w 2 := by dsimp [fn]; rw [hfn_eq]; rfl
        have hfn3 : fn 3 = (1 / 10 : ℝ) * w 3 := by dsimp [fn]; rw [hfn_eq]; rfl
        rw [hG_eq]
        change |w 0 - (u 0 - v 0) * 10| ^ 2 + |w 1 - (u 1 - v 1) * 10| ^ 2 +
            |w 2 - (v 2 - u 2) * 10| ^ 2 + |w 3 - (v 3 - u 3) * 10| ^ 2 =
          10 ^ 2 * (|d 0| ^ 2 + |d 1| ^ 2 + |d 2| ^ 2 + |d 3| ^ 2)
        simp only [sq_abs, hd_c, hfp0, hfp1, hfp2, hfp3, hfn0, hfn1, hfn2, hfn3]
        ring
      have h1 : 0 ≤ ‖G w‖ := norm_nonneg _
      have h2 : 0 ≤ 10 * ‖d‖ := mul_nonneg (by norm_num) (norm_nonneg _)
      nlinarith
    rw [hGw_norm]
    linarith
  obtain ⟨w, hw_mem, hw_fix⟩ := brouwer_closedBall_half G hG_cont hG_maps
  have heq_e : eTilde (pPos w hw_mem) = eTilde (pNeg w hw_mem) := by
    have hG_eq : G w = (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![w 0 - (eTilde (pPos w hw_mem) 0 - eTilde (pNeg w hw_mem) 0) * 10,
          w 1 - (eTilde (pPos w hw_mem) 1 - eTilde (pNeg w hw_mem) 1) * 10,
          w 2 - (eTilde (pNeg w hw_mem) 2 - eTilde (pPos w hw_mem) 2) * 10,
          w 3 - (eTilde (pNeg w hw_mem) 3 - eTilde (pPos w hw_mem) 3) * 10] := by
      dsimp [G]; rw [dif_pos hw_mem]
    have h0 := congr_arg (fun z : E4 => z 0) hw_fix
    have h1 := congr_arg (fun z : E4 => z 1) hw_fix
    have h2 := congr_arg (fun z : E4 => z 2) hw_fix
    have h3 := congr_arg (fun z : E4 => z 3) hw_fix
    rw [hG_eq] at h0 h1 h2 h3
    change w 0 - (eTilde (pPos w hw_mem) 0 - eTilde (pNeg w hw_mem) 0) * 10 = w 0 at h0
    change w 1 - (eTilde (pPos w hw_mem) 1 - eTilde (pNeg w hw_mem) 1) * 10 = w 1 at h1
    change w 2 - (eTilde (pNeg w hw_mem) 2 - eTilde (pPos w hw_mem) 2) * 10 = w 2 at h2
    change w 3 - (eTilde (pNeg w hw_mem) 3 - eTilde (pPos w hw_mem) 3) * 10 = w 3 at h3
    apply PiLp.ext
    intro i
    fin_cases i
    · change eTilde (pPos w hw_mem) 0 = eTilde (pNeg w hw_mem) 0; linarith
    · change eTilde (pPos w hw_mem) 1 = eTilde (pNeg w hw_mem) 1; linarith
    · change eTilde (pPos w hw_mem) 2 = eTilde (pNeg w hw_mem) 2; linarith
    · change eTilde (pPos w hw_mem) 3 = eTilde (pNeg w hw_mem) 3; linarith
  exact pPos_ne_pNeg w hw_mem (heTilde_inj heq_e)

end OMA.P_mo_507132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507132.main) := OMA.P_mo_507132.disproof_body
