import OMAStatements.S_mo_489123

open Set Filter Metric
open scoped Topology NNReal ContDiff

namespace OMA.P_mo_489123

open OMA.S_mo_489123

/-- The small perturbation argument from the smooth Schoenflies reduction. -/
private theorem smallPerturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {u : E → E} {C : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith C u) (hC : C < 1) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x + u x) ∧
      ContDiff ℝ ∞ (e : E → E) ∧ ContDiff ℝ ∞ (e.symm : E → E) := by
  let T : E → E := fun x => x + u x
  let I := ContinuousLinearEquiv.refl ℝ E
  have hT : ApproximatesLinearOn T (I : E →L[ℝ] E) univ C := by
    apply LipschitzOnWith.approximatesLinearOn
    simpa [T, I, Pi.sub_def] using hlip.lipschitzOnWith (s := (univ : Set E))
  have hI : C < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    simpa [I] using hC
  let e := hT.toHomeomorph T (Or.inr hI)
  have differential (x : E) : ‖-fderiv ℝ u x‖ < 1 := by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hlip).trans_lt (show (C : ℝ) < 1 from hC)
  let L := fun x => ContinuousLinearEquiv.ofUnit (Units.oneSub _ (differential x))
  have hL (x : E) : (L x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ u x := by
    change ((Units.oneSub _ (differential x) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = _
    rw [Units.val_oneSub, sub_neg_eq_add, ContinuousLinearMap.one_def]
  have hs : ContDiff ℝ ∞ (e : E → E) := contDiff_id.add hu
  have hd (x : E) : HasFDerivAt e (L x : E →L[ℝ] E) x := by
    rw [hL]
    exact (hasFDerivAt_id x).add ((hu.differentiable (by simp)) x).hasFDerivAt
  exact ⟨e, fun _ => rfl, hs, e.contDiff_symm hd hs⟩

private def direction (d : ℕ) : Space d := fun _ => 1

private theorem norm_direction (d : ℕ) : ‖direction d‖ = 1 := by
  change ‖(fun _ : Fin (d + 1) => (1 : ℝ))‖ = 1
  rw [pi_norm_const, norm_one]

private theorem exists_move {d k : ℕ} (c : Space d) :
    ∃ g : CompactDiff d k, g.homeomorph c ≠ c ∧
      ∀ x, 1 ≤ dist x c → g.homeomorph x = x := by
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let v : Space d → Space d := fun x => b x • direction d
  have hv : ContDiff ℝ ∞ v := b.contDiff.smul contDiff_const
  have hv_compact : HasCompactSupport v :=
    b.hasCompactSupport.smul_right (f' := fun _ => direction d)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hv_compact hv (by simp)
  let t : ℝ := 1 / ((K : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let C : ℝ≥0 := ⟨t * (K : ℝ), mul_nonneg ht.le K.coe_nonneg⟩
  have hC : C < 1 := by
    change t * (K : ℝ) < 1
    dsimp [t]
    rw [one_div, ← div_eq_inv_mul]
    exact (div_lt_one (by positivity : 0 < (K : ℝ) + 1)).2 (by linarith)
  let u : Space d → Space d := fun x => t • v x
  have hu : ContDiff ℝ ∞ u := (contDiff_const (c := t)).smul hv
  have hlip : LipschitzWith C u := by
    refine lipschitzWith_iff_norm_sub_le.2 fun x y => ?_
    change ‖t • v x - t • v y‖ ≤ (t * (K : ℝ)) * ‖x - y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.norm_sub_le x y) ht.le
  obtain ⟨e, he, hsm, hsym⟩ := smallPerturbation hu hlip hC
  have hfix (x : Space d) (hx : 1 ≤ dist x c) : e x = x := by
    rw [he]
    have hb : b x = 0 := b.zero_of_le_dist hx
    simp [u, v, hb]
  have hb : b c = 1 := b.one_of_mem_closedBall (by simp [b])
  have hmove : e c ≠ c := by
    rw [he]
    simp only [u, v, hb, one_smul]
    intro heq
    have hdir : direction d ≠ 0 := by
      intro hz
      simpa [hz] using norm_direction d
    exact smul_ne_zero ht.ne' hdir (add_left_cancel (heq.trans (add_zero c).symm))
  have hk : (k : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)
  exact ⟨⟨e, hsm.of_le hk, hsym.of_le hk,
    ⟨closedBall c 1, isCompact_closedBall _ _, fun x hx => hfix x (le_of_lt (lt_of_not_ge hx))⟩⟩,
    hmove, hfix⟩

private def stage (d k n : ℕ) : Set (CompactDiff d k) :=
  {f | ∀ x, (n : ℝ) < ‖x‖ → f.homeomorph x = x}

private theorem inducing_data (d k : ℕ) :
    Topology.IsInducing (topologyData (d := d) (k := k)) := ⟨rfl⟩

private theorem stage_closed (d k n : ℕ) : IsClosed (stage d k n) := by
  let X := {x : Space d // (n : ℝ) < ‖x‖}
  have eqn : stage d k n = ⋂ x : X, {f | f.homeomorph x.val = x.val} := by
    ext f
    simp only [stage, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [eqn]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((continuous_eval_const (F := C(Space d, Space d)) x.val).comp
    (continuous_fst.comp (inducing_data d k).continuous)) continuous_const

private def compose {d k : ℕ} (f g : CompactDiff d k) : CompactDiff d k where
  homeomorph := f.homeomorph.trans g.homeomorph
  smooth := g.smooth.comp f.smooth
  smooth_symm := f.smooth_symm.comp g.smooth_symm
  support := by
    obtain ⟨K, hK, hf⟩ := f.support
    obtain ⟨L, hL, hg⟩ := g.support
    refine ⟨K ∪ L, hK.union hL, fun x hx => ?_⟩
    change g.homeomorph (f.homeomorph x) = x
    rw [hf x (fun hxK => hx (Or.inl hxK)), hg x (fun hxL => hx (Or.inr hxL))]

private theorem compactOpen_of_eqOn {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {l : Filter ι} {g : ι → C(α, β)} {f : C(α, β)}
    (h : ∀ K : Set α, IsCompact K → ∀ᶠ j in l, EqOn (g j) f K) :
    Tendsto g l (𝓝 f) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.2
  intro K hK U _ hf
  filter_upwards [h K hK] with j hj x hx
  rw [hj hx]
  exact hf hx

private theorem stage_nowhereDense (d k n : ℕ) : IsNowhereDense (stage d k n) := by
  refine (stage_closed d k n).isNowhereDense_iff.2 (eq_empty_iff_forall_notMem.2 ?_)
  intro f hfInt
  have hf : f ∈ stage d k n := interior_subset hfInt
  let c (m : ℕ) : Space d := ((m : ℝ) + n + 2) • direction d
  have hc (m : ℕ) : ‖c m‖ = (m : ℝ) + n + 2 := by
    rw [show c m = ((m : ℝ) + n + 2) • direction d from rfl, norm_smul, norm_direction,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  choose g hg hfix using fun m => exists_move (k := k) (c m)
  let G (m : ℕ) := compose f (g m)
  have hout (m : ℕ) : G m ∉ stage d k n := by
    intro hm
    have hn : (n : ℝ) < ‖c m‖ := by
      rw [hc]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfc : f.homeomorph (c m) = c m := hf _ hn
    have hGc := hm (c m) hn
    change (g m).homeomorph (f.homeomorph (c m)) = c m at hGc
    rw [hfc] at hGc
    exact hg m hGc
  have hlocal (K : Set (Space d)) (hK : IsCompact K) :
      ∀ᶠ m in atTop, ∀ x ∈ K, ((G m).homeomorph : Space d → Space d) =ᶠ[𝓝 x] f.homeomorph := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
    have hcompact : IsCompact (f.homeomorph '' closedBall (0 : Space d) (R + 1)) :=
      (isCompact_closedBall _ _).image f.homeomorph.continuous
    obtain ⟨S, hS⟩ := hcompact.isBounded.subset_closedBall (0 : Space d)
    obtain ⟨M, hM⟩ := exists_nat_gt S
    filter_upwards [eventually_ge_atTop M] with m hm x hx
    have hxball : x ∈ ball (0 : Space d) (R + 1) := by
      have hxR := mem_closedBall.1 (hR hx)
      exact mem_ball.2 (by linarith)
    filter_upwards [isOpen_ball.mem_nhds hxball] with y hy
    have hyS := mem_closedBall.1 (hS ⟨y, ball_subset_closedBall hy, rfl⟩)
    rw [dist_zero_right] at hyS
    have hmR : (M : ℝ) ≤ m := by exact_mod_cast hm
    have hdist : 1 ≤ dist (f.homeomorph y) (c m) := by
      have hb := norm_sub_norm_le (c m) (f.homeomorph y)
      rw [hc, ← dist_eq_norm, dist_comm] at hb
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hfix m _ hdist
  have hforward : Tendsto (fun m => forwardMap (G m)) atTop (𝓝 (forwardMap f)) := by
    apply compactOpen_of_eqOn
    intro K hK
    filter_upwards [hlocal K hK] with m hm x hx
    exact (hm x hx).eq_of_nhds
  have hderiv (j : Fin k) :
      Tendsto (fun m => derivativeMap (G m) j) atTop (𝓝 (derivativeMap f j)) := by
    apply compactOpen_of_eqOn
    intro K hK
    filter_upwards [hlocal K hK] with m hm x hx
    exact ((hm x hx).iteratedFDeriv ℝ (j.val + 1)).eq_of_nhds
  have hlim : Tendsto G atTop (𝓝 f) :=
    (inducing_data d k).tendsto_nhds_iff.2 (hforward.prodMk_nhds (tendsto_pi_nhds.2 hderiv))
  have hmem : ∀ᶠ m in atTop, G m ∈ stage d k n :=
    hlim.eventually (mem_interior_iff_mem_nhds.1 hfInt)
  obtain ⟨m, hm⟩ := hmem.exists
  exact hout m hm

private theorem stages_cover (d k : ℕ) : (⋃ n, stage d k n) = univ := by
  refine eq_univ_of_forall fun f => ?_
  obtain ⟨K, hK, hf⟩ := f.support
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine mem_iUnion.2 ⟨n, fun x hx => hf x (fun hxK => ?_)⟩
  have hr : ‖x‖ ≤ R := by simpa using hR hxK
  exact (lt_trans hn hx).not_ge hr

end OMA.P_mo_489123

theorem OMA.solution : type_of% @OMA.S_mo_489123.main := by
  intro d k _
  have h := isMeagre_iUnion (fun n => (OMA.P_mo_489123.stage_nowhereDense d k n).isMeagre)
  rw [OMA.P_mo_489123.stages_cover] at h
  exact h.mono (Set.subset_univ _)
