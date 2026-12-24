import OMAStatements.S_mo_489123
import Mathlib

-- Problem: mo-489123
-- Upstream: https://mathoverflow.net/questions/489123
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped NNReal Topology


namespace OMA.Aux_mo_489123
open OMA.S_mo_489123 Filter Set

lemma move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (p : E) (k : ℕ) :
    ∃ H : E ≃ₜ E, ContDiff ℝ (k : WithTop ℕ∞) H ∧
      ContDiff ℝ (k : WithTop ℕ∞) H.symm ∧ H p ≠ p ∧
      ∀ x, 2 ≤ dist x p → H x = x := by
  let b : ContDiffBump p := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u := fun x => b x • v
  have hu (m : ℕ) : ContDiff ℝ (m : WithTop ℕ∞) u :=
    b.contDiff.smul contDiff_const
  have hs : HasCompactSupport u :=
    b.hasCompactSupport.smul_right (f' := fun _ => v)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs (hu 1) (by simp)
  let t : ℝ := ((L : ℝ) + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let g := fun x => t • u x
  let c := ‖t‖₊ * L
  have hc : (c : ℝ) < 1 := by
    simp only [c, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos ht]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < (L : ℝ) + 1)).2 (by linarith)
  have hg : LipschitzWith c g := (lipschitzWith_smul t).comp hL
  have hd (m : ℕ) : ContDiff ℝ (m : WithTop ℕ∞) g := contDiff_const.smul (hu m)
  let F := fun x => x + g x
  have ha : ApproximatesLinearOn F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ c := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x - y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x - y) = g x - g y by abel]
    exact lipschitzWith_iff_norm_sub_le.mp hg x y
  let H := ha.toHomeomorph F (Or.inr (by
    change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    exact_mod_cast hc))
  have hH : ContDiff ℝ (k : WithTop ℕ∞) H := contDiff_id.add (hd k)
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · have hD (x : E) : ∃ A : E ≃L[ℝ] E, HasFDerivAt H (A : E →L[ℝ] E) x := by
      let D := fderiv ℝ g x
      let A := ContinuousLinearMap.id ℝ E + D
      have hk : A.toLinearMap.ker = ⊥ := by
        apply LinearMap.ker_eq_bot'.mpr
        intro z hz
        change z + D z = 0 at hz
        by_contra hn
        have hlt : ‖D z‖ < ‖z‖ := (D.le_opNorm z).trans_lt
          (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn)
            ((norm_fderiv_le_of_lipschitz ℝ hg).trans_lt hc))
        rw [eq_neg_of_add_eq_zero_right hz, norm_neg] at hlt
        exact lt_irrefl _ hlt
      have hr := LinearMap.range_eq_top.mpr
        (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
      exact ⟨ContinuousLinearEquiv.ofBijective A hk hr,
        (hasFDerivAt_id x).add (((hd 1).differentiable (by simp) x).hasFDerivAt)⟩
    choose A hA using hD
    exact H.contDiff_symm hA hH
  · change p + t • (b p • v) ≠ p
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]
    simpa using smul_ne_zero ht.ne' hv
  · intro x hx
    change x + t • (b x • v) = x
    rw [b.zero_of_le_dist hx, zero_smul, smul_zero, add_zero]

variable {d k : ℕ}

def fixedOutside (d k n : ℕ) : Set (CompactDiff d k) :=
  {f | ∀ x, (n : ℝ) ≤ ‖x‖ → f.homeomorph x = x}

lemma perturb {n : ℕ} {f : CompactDiff d k} (hf : f ∈ fixedOutside d k n) (m : ℕ) :
    ∃ g : CompactDiff d k, g ∉ fixedOutside d k n ∧
      ∀ x, ‖x‖ < (m : ℝ) → g.homeomorph x = f.homeomorph x := by
  obtain ⟨p, hp⟩ := exists_norm_eq (Space d) (by positivity : 0 ≤ (m : ℝ) + n + 2)
  obtain ⟨H, hH, hI, hne, hfix⟩ := move p k
  obtain ⟨K, hK, hF⟩ := f.support
  have hs : ∃ S : Set (Space d), IsCompact S ∧
      ∀ x ∉ S, (H.trans f.homeomorph) x = x := by
    refine ⟨K ∪ Metric.closedBall p 2, hK.union (isCompact_closedBall _ _), ?_⟩
    intro x hx
    simp only [mem_union, Metric.mem_closedBall, not_or, not_le] at hx
    exact (congrArg f.homeomorph (hfix x hx.2.le)).trans (hF x hx.1)
  refine ⟨⟨H.trans f.homeomorph, f.smooth.comp hH, hI.comp f.smooth_symm, hs⟩, ?_, ?_⟩
  · intro h
    have hn : (n : ℝ) ≤ ‖p‖ := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hne (f.homeomorph.injective ((h p hn).trans (hf p hn).symm))
  · intro x hx
    apply congrArg f.homeomorph
    apply hfix
    have h := dist_triangle p x 0
    rw [dist_zero_right, dist_zero_right, dist_comm p x] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma conv {f : CompactDiff d k} {g : ℕ → CompactDiff d k}
    (h : ∀ (m : ℕ) (x : Space d), ‖x‖ < (m : ℝ) → (g m).homeomorph x = f.homeomorph x) :
    Tendsto g atTop (𝓝 f) := by
  have hi : Topology.IsInducing (@topologyData d k) := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff]
  apply Tendsto.prodMk_nhds
  · apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U _ hU
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with m hm
    intro x hx
    have hx' := Metric.mem_ball.mp (hr hx)
    rw [dist_zero_right] at hx'
    change (g m).homeomorph x ∈ U
    rw [h m x (hx'.trans_le hm)]
    exact hU hx
  · apply tendsto_pi_nhds.mpr
    intro j
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U _ hU
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with m hm
    intro x hx
    have hx' := Metric.mem_ball.mp (hr hx)
    rw [dist_zero_right] at hx'
    have he : ⇑(g m).homeomorph =ᶠ[𝓝 x] ⇑f.homeomorph :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (hx'.trans_le hm))).mono (h m)
    change iteratedFDeriv ℝ (j.val + 1) (g m).homeomorph x ∈ U
    rw [(he.iteratedFDeriv ℝ _).eq_of_nhds]
    exact hU hx

lemma small (d k n : ℕ) : IsNowhereDense (fixedOutside d k n) := by
  have hi : Topology.IsInducing (@topologyData d k) := ⟨rfl⟩
  have hc : IsClosed (fixedOutside d k n) := by
    simp only [fixedOutside, ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_eq (hi.continuous.fst.eval continuous_const) continuous_const
  rw [IsNowhereDense, hc.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro f hf
  choose g hg he using perturb (interior_subset hf)
  exact ((conv he).eventually (mem_interior_iff_mem_nhds.mp hf)).exists.elim
    fun m hm => hg m hm

end OMA.Aux_mo_489123

open OMA.Aux_mo_489123 in
theorem OMA.solution : type_of% @OMA.S_mo_489123.main := by
  intro d k _
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun n => (small d k n).isMeagre)
  intro f _
  obtain ⟨K, hK, h⟩ := f.support
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  intro x hx
  apply h
  intro hKx
  have hx' := Metric.mem_ball.mp (hr hKx)
  rw [dist_zero_right] at hx'
  exact (hx'.trans hn).not_ge hx
