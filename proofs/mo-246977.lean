import OMAStatements.S_mo_246977

namespace OMA.S_mo_246977
open Filter Metric Set
open scoped Topology NNReal ENNReal
noncomputable section

private lemma mult_analytic (t : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (multiplier t n) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    unfold multiplier
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert u t hu ih =>
    have he : multiplier (insert u t) n = (fun y => (y - u) ^ n u) * multiplier t n := by
      funext y
      simp [multiplier, Finset.prod_insert hu]
    rw [he]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul ih

private lemma mult_ne (t : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) :
    ∀ᶠ y in 𝓝[≠] z, multiplier t n y ≠ 0 := by
  have h : ∀ᶠ y in 𝓝[≠] z, ∀ u ∈ t, y ≠ u := by
    refine (t.eventually_all).mpr fun u _ => ?_
    by_cases hu : z = u
    · subst u
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds hu).filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with y hy
  exact Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hy u hu))

-- Every point admits a local clearing power. A finite subcover gives a
-- single polynomial clearing all poles on the closed disk.
private lemma necessity {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z) : RadiusTest f := by
  classical
  intro R hR
  choose n hn using hf
  let U (u : ℂ) := {z | AnalyticAt ℂ (fun y => (y - u) ^ n u • f y) z}
  obtain ⟨t, ht⟩ := (isCompact_closedBall (2:ℂ) (R:ℝ)).elim_finite_subcover U
    (fun _ => isOpen_analyticAt _ _) (fun z _ => mem_iUnion.mpr ⟨z, hn z⟩)
  have hA : AnalyticOnNhd ℂ (multiplier t n * f) (closedBall 2 R) := by
    intro z hz
    obtain ⟨u, hu⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hut, h⟩ := mem_iUnion.mp hu
    have he : multiplier t n * f =
        multiplier (t.erase u) n * (fun y => (y - u) ^ n u • f y) := by
      funext y
      simp only [multiplier, Pi.mul_apply, smul_eq_mul, ← mul_assoc,
        Finset.prod_erase_mul _ _ hut]
    rw [he]
    exact (mult_analytic _ _ _).mul h
  have hp := hA.differentiableOn.hasFPowerSeriesOnBall hR
  exact ⟨t, n, _, hp.hasFPowerSeriesAt, hp.r_le⟩

-- The numerator agrees with den * f only as a germ at 2. This is enough
-- to compare any two quotients, even at common zeros of their denominators.
private structure Patch (f : ℂ → ℂ) (U : Set ℂ) where
  num : ℂ → ℂ
  den : ℂ → ℂ
  numAnalytic : AnalyticOnNhd ℂ num U
  denAnalytic : AnalyticOnNhd ℂ den U
  denNonzero : ∀ z : ℂ, ∀ᶠ y in 𝓝[≠] z, den y ≠ 0
  germ : num =ᶠ[𝓝 2] den * f

private lemma hasPatch {f : ℂ → ℂ} (h : RadiusTest f) {R : ℝ≥0} (hR : 0 < R) :
    Nonempty (Patch f (ball 2 (R:ℝ))) := by
  obtain ⟨t,n,p,hp,hr⟩ := h R hR
  refine ⟨⟨fun y => p.sum (y - 2), multiplier t n, ?_, fun z _ => mult_analytic t n z,
    mult_ne t n, ?_⟩⟩
  · intro z hz
    have hz' : z - 2 ∈ eball 0 p.radius := by
      apply eball_subset_eball hr
      rw [eball_coe, mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hz
    exact (FormalMultilinearSeries.analyticOnNhd _ hz').fun_comp
      (f := fun y : ℂ => y - 2) (x := z) (analyticAt_id.fun_sub analyticAt_const)
  · filter_upwards [hp.eventually_hasSum_sub] with y hy
    exact hy.tsum_eq

private def Patch.ratio {f : ℂ → ℂ} {U : Set ℂ} (P : Patch f U) : ℂ → ℂ := P.num / P.den

private lemma Patch.merom {f : ℂ → ℂ} {U : Set ℂ} (P : Patch f U) :
    MeromorphicOn P.ratio U := fun z hz =>
  (P.numAnalytic z hz).meromorphicAt.div (P.denAnalytic z hz).meromorphicAt

-- Continue the cross-multiplied identity. On a punctured neighborhood
-- both denominators are nonzero, so their normalized quotients agree.
private lemma Patch.agree {f : ℂ → ℂ} {U V : Set ℂ} (P : Patch f U) (Q : Patch f V)
    (ho : IsOpen (U ∩ V)) (hc : IsPreconnected (U ∩ V)) (h2 : (2:ℂ) ∈ U ∩ V)
    {z : ℂ} (hz : z ∈ U ∩ V) :
    toMeromorphicNFAt P.ratio z z = toMeromorphicNFAt Q.ratio z z := by
  have hcross : EqOn (P.num * Q.den) (Q.num * P.den) (U ∩ V) := by
    have hA := (P.numAnalytic.mono (inter_subset_left (t := V))).mul
      (Q.denAnalytic.mono inter_subset_right)
    have hB := (Q.numAnalytic.mono (inter_subset_right (s := U))).mul
      (P.denAnalytic.mono inter_subset_left)
    refine hA.eqOn_of_preconnected_of_eventuallyEq hB hc h2 ?_
    filter_upwards [P.germ, Q.germ] with y hy hy'
    simp only [Pi.mul_apply, hy, hy']
    ac_rfl
  apply Filter.EventuallyEq.eq_of_nhds (g := toMeromorphicNFAt Q.ratio z)
  apply toMeromorphicNFAt_eventuallyEq_nhds_congr
  filter_upwards [P.denNonzero z, Q.denNonzero z,
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with y hp hq hy
  exact (div_eq_div_iff hp hq).mpr (hcross hy)

private lemma sufficiency {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : RightEquation a f)
    (hf : RadiusTest f) : ∃ F : ℂ → ℂ, RightEquation a F ∧ ∀ z, MeromorphicAt F z := by
  classical
  let I := {R : ℝ≥0 // 0 < R}
  let U : I → Set ℂ := fun R => ball 2 (R.val:ℝ)
  have h2 (R : I) : (2:ℂ) ∈ U R := mem_ball_self (NNReal.coe_pos.mpr R.property)
  let P (R : I) : Patch f (U R) := Classical.choice (hasPatch hf R.property)
  have cover (z : ℂ) : ∃ R, z ∈ U R := by
    have h : 0 < dist z 2 + 1 := add_pos_of_nonneg_of_pos dist_nonneg one_pos
    exact ⟨⟨⟨_, h.le⟩, h⟩, mem_ball.mpr (lt_add_one _)⟩
  -- For each point choose one disk containing it. Agreement makes the
  -- resulting function equal to a single normalized quotient on each disk.
  choose r hr using cover
  let F := fun z => toMeromorphicNFAt (P (r z)).ratio z z
  have loc {V : Set ℂ} (Q : Patch f V) (ho : IsOpen V) (hc : Convex ℝ V)
      (hv : (2:ℂ) ∈ V) : EqOn F (toMeromorphicNFOn Q.ratio V) V := by
    intro z hz
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt Q.merom hz]
    exact (P (r z)).agree Q (isOpen_ball.inter ho)
      (((convex_ball _ _).inter hc).isPreconnected) ⟨h2 _, hv⟩ ⟨hr z,hz⟩
  refine ⟨F, ?_, ?_⟩
  · let H := {z : ℂ | 1 < z.re}
    have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
    have hc : Convex ℝ H := convex_halfSpace_gt Complex.reLm.isLinear 1
    let Q : Patch f H := ⟨f, 1, fun z hz => (ha z hz).1, fun _ _ => analyticAt_const,
      fun _ => Eventually.of_forall fun _ => one_ne_zero, by simp⟩
    have he : EqOn F f H := by
      intro z hz
      rw [loc Q ho hc (by simp [H]) hz, toMeromorphicNFOn_eq_toMeromorphicNFAt Q.merom hz]
      have hq : Q.ratio = f := by simp [Patch.ratio, Q]
      rw [hq, toMeromorphicNFAt_eq_self.mpr (ha z hz).1.meromorphicNFAt]
    intro z hz
    have e : F =ᶠ[𝓝 z] f := (ho.eventually_mem hz).mono fun _ hy => he hy
    rw [analyticAt_congr e, e.deriv_eq, e.eq_of_nhds]
    exact ha z hz
  · intro z
    have h := loc (P (r z)) isOpen_ball (convex_ball _ _) (h2 _)
    have he : toMeromorphicNFOn (P (r z)).ratio (U (r z)) =ᶠ[𝓝 z] F :=
      (isOpen_ball.eventually_mem (hr z)).mono fun _ hy => (h hy).symm
    exact ((meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn z
      (hr z)).congr (he.filter_mono nhdsWithin_le_nhds)

open ArithmeticFunction

-- The reduced coefficients are bounded since 0 ≤ Λ(n) ≤ log n.
-- Termwise differentiation recovers the prescribed logarithmic derivative.
private lemma right_euler {a : ℕ → ℂ} (ha : ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C) :
    RightEquation a (euler a) := by
  obtain ⟨C,hC⟩ := ha
  have hbound : LSeries.abscissaOfAbsConv (coeff a) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨C, fun n _ => ?_⟩
    have hp : 0 ≤ Real.log (n:ℝ) := vonMangoldt_nonneg.trans vonMangoldt_le_log
    rw [coeff, norm_mul, Complex.norm_of_nonneg (div_nonneg vonMangoldt_nonneg hp)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ vonMangoldt_le_log hp)).trans
      (hC n)
  intro s hs
  have hs' : LSeries.abscissaOfAbsConv (coeff a) < s.re :=
    hbound.trans_lt (by simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.mpr hs)
  refine ⟨((LSeries_analyticOnNhd _ _ hs').neg).cexp, Complex.exp_ne_zero _, ?_⟩
  have hD : deriv (euler a) s / euler a s = LSeries (LSeries.logMul (coeff a)) s := by
    unfold euler
    rw [((LSeries_hasDerivAt hs').fun_neg.cexp).deriv, neg_neg, mul_comm,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hterm : (fun n : ℕ => a n * (vonMangoldt n : ℂ) / (n : ℂ) ^ s) =
      LSeries.term (LSeries.logMul (coeff a)) s := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, LSeries.logMul, coeff]
    have hl : Complex.log n = (Real.log n : ℂ) := by
      rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [hl, mul_left_comm, ← Complex.ofReal_mul]
    by_cases he : Real.log n = 0
    · have hv : vonMangoldt n = 0 := le_antisymm (vonMangoldt_le_log.trans_eq he)
        vonMangoldt_nonneg
      simp [hv]
    rw [mul_div_cancel₀ _ he]
  rw [hD, hterm]
  exact Summable.hasSum (LSeriesSummable_logMul_of_lt_re hs')

-- Any two right half-plane solutions differ by a constant factor.
private lemma same_germ {a : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : RightEquation a f) (hg : RightEquation a g) :
    ∃ c : ℂ, (fun z => c * f z) =ᶠ[𝓝 2] g := by
  let H := {z : ℂ | 1 < z.re}
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ H := convex_halfSpace_gt Complex.reLm.isLinear 1
  have hd : DifferentiableOn ℂ (g / f) H := by
    intro z hz
    exact ((hg z hz).1.differentiableAt.div (hf z hz).1.differentiableAt
      (hf z hz).2.1).differentiableWithinAt
  have he : EqOn (deriv (g / f)) 0 H := by
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hf z hz
    obtain ⟨k₁,k₂,k₃⟩ := hg z hz
    have hx := (div_eq_div_iff k₂ h₂).mp (k₃.unique h₃)
    rw [deriv_div k₁.differentiableAt h₁.differentiableAt h₂, hx, mul_comm (deriv f z),
      sub_self, zero_div, Pi.zero_apply]
  obtain ⟨c,hc'⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected hd he
  refine ⟨c, ?_⟩
  filter_upwards [ho.mem_nhds (show (2:ℂ) ∈ H by simp [H])] with z hz
  exact ((div_eq_iff (hf z hz).2.1).mp (hc' z hz)).symm

end
end OMA.S_mo_246977

open OMA.S_mo_246977 in
theorem OMA.solution : type_of% @OMA.S_mo_246977.main := by
  intro a ha
  have hg := right_euler ha
  constructor
  · rintro ⟨f,hf,hm⟩
    obtain ⟨c,hc⟩ := same_germ hf hg
    intro R hR
    have h : ∀ z, MeromorphicAt (fun y => c * f y) z :=
      fun z => (MeromorphicAt.const c z).mul (hm z)
    obtain ⟨t,n,p,hp,hr⟩ := necessity h R hR
    exact ⟨t,n,p,hp.congr (Filter.EventuallyEq.rfl.mul hc),hr⟩
  · exact sufficiency hg
