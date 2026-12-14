import OMAStatements.S_mo_324216

namespace OMA.S_mo_324216
open Set Filter Metric
open scoped Topology NNReal ENNReal

lemma ent_diff (f : R) : Differentiable ℂ f.val := f.property
lemma ent_an (f : R) (z : ℂ) : AnalyticAt ℂ f.val z := (ent_diff f).analyticAt z
lemma ent_anOn (f : R) : AnalyticOnNhd ℂ f.val univ := fun z _ => ent_an f z

lemma ent_not_ev_zero {f : R} (hf : f ≠ 0) (z : ℂ) : ¬ (∀ᶠ w in 𝓝 z, f.val w = 0) := by
  intro h
  apply hf
  apply Subtype.ext
  have h2 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) univ := fun w _ => analyticAt_const
  exact (ent_anOn f).eq_of_eventuallyEq h2 (show f.val =ᶠ[𝓝 z] 0 from h)

lemma ent_eventually_ne {f : R} (hf : f ≠ 0) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, f.val w ≠ 0 :=
  ((ent_an f z).eventually_eq_zero_or_eventually_ne_zero).resolve_left (ent_not_ev_zero hf z)

instance ent_nontrivial : Nontrivial R :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun f : R => f.val 0) h)⟩⟩

instance ent_domain : IsDomain R := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial R).2
  refine ⟨⟨?_⟩, inferInstance⟩
  intro f g h
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  have hfun (w : ℂ) : f.val w * g.val w = 0 := congrArg (fun f : R => f.val w) h
  have hg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g.val w = 0 := (ent_eventually_ne hf 0).mono fun w hw => (mul_eq_zero.mp (hfun w)).resolve_left hw
  apply Subtype.ext
  have h2 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) univ := fun w _ => analyticAt_const
  exact (ent_anOn g).eq_of_frequently_eq h2 hg.frequently

lemma ent_factor_local {f : R} (hf : f ≠ 0) (z : ℂ) :
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      (∀ᶠ w in 𝓝 z, f.val w = (w-z)^n * g w) :=
  (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff (ent_an f z)).2 (ent_not_ev_zero hf z)

lemma ent_ev_ne_punct (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin

lemma ent_eq_punct {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique (hf.continuousWithinAt.tendsto.congr' h) hg.continuousWithinAt.tendsto

lemma ent_patch {F : ℂ → ℂ}
    (hF : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ g =ᶠ[𝓝[≠] z] F) :
    ∃ f : R, ∀ z, f.val =ᶠ[𝓝[≠] z] F := by
  classical
  choose g hg he using hF
  let f : ℂ → ℂ := fun z => g z z
  have H (z : ℂ) : f =ᶠ[𝓝 z] g z := by
    have hev : ∀ᶠ w in 𝓝 z, w ≠ z → g z w = F w := eventually_nhdsWithin_iff.mp (he z)
    filter_upwards [hev.eventually_nhds, (hg z).eventually_analyticAt] with w hw hw'
    by_cases e : w = z
    · subst w; rfl
    · have hao : ∀ᶠ v in 𝓝 w, v ≠ z := isOpen_ne.mem_nhds e
      have hev' : g z =ᶠ[𝓝 w] F := by
        filter_upwards [hw, hao] with v hv1 hv2 using hv1 hv2
      change g w w = g z w
      exact ent_eq_punct (hg w).continuousAt hw'.continuousAt ((he w).trans (hev'.filter_mono nhdsWithin_le_nhds).symm)
  exact ⟨⟨f, fun z => (hg z).differentiableAt.congr_of_eventuallyEq (H z)⟩,
    fun z => ((H z).filter_mono nhdsWithin_le_nhds).trans (he z)⟩

noncomputable def entLin (z : ℂ) : R :=
  ⟨fun w => w-z, by change Differentiable ℂ (fun w : ℂ => w-z); fun_prop⟩

lemma ent_val_mul (f g : R) (w : ℂ) : (f*g).val w = f.val w * g.val w := rfl
lemma ent_val_pow (f : R) (n : ℕ) (w : ℂ) : (f^n).val w = f.val w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ent_val_mul, ih, pow_succ]
lemma ent_val_lin (z w : ℂ) : (entLin z).val w = w-z := rfl

lemma ent_factor {f : R} (hf : f ≠ 0) (z : ℂ) :
    ∃ (n : ℕ) (v : R), v.val z ≠ 0 ∧ f = entLin z ^ n * v := by
  obtain ⟨n,g,hg,hgz,he⟩ := ent_factor_local hf z
  let F : ℂ → ℂ := fun w => f.val w / (w-z)^n
  have hFz : g =ᶠ[𝓝[≠] z] F := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, ent_ev_ne_punct z] with w hw hwz
    dsimp [F]
    rw [hw, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hwz))]
  obtain ⟨v,hv⟩ := ent_patch (F := F) (fun w => by
    by_cases h : w = z
    · subst w; exact ⟨g,hg,hFz⟩
    exact ⟨F, (ent_an f w).fun_div ((analyticAt_id.sub analyticAt_const).pow n)
      (pow_ne_zero _ (sub_ne_zero.mpr h)), EventuallyEq.rfl⟩)
  refine ⟨n,v, ?_, ?_⟩
  · rwa [ent_eq_punct (ent_an v z).continuousAt hg.continuousAt ((hv z).trans hFz.symm)]
  apply Subtype.ext
  funext w
  have H : f.val =ᶠ[𝓝[≠] w] (fun u => (u-z)^n * v.val u) := by
    have hne : ∀ᶠ u in 𝓝[≠] w, u ≠ z := by
      by_cases h : w = z
      · subst z; exact ent_ev_ne_punct w
      exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [hv w, hne] with u hu huz
    dsimp [F] at hu
    rw [hu, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr huz))]
  change f.val w = (entLin z ^ n * v).val w
  rw [ent_val_mul, ent_val_pow, ent_val_lin]
  exact ent_eq_punct (ent_an f w).continuousAt
    (((analyticAt_id.sub analyticAt_const).pow n).mul (ent_an v w)).continuousAt H

lemma ent_dvd_of_local {a b : R} (ha : a ≠ 0)
    (h : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ (∀ᶠ w in 𝓝[≠] z, b.val w = a.val w * g w)) : a ∣ b := by
  obtain ⟨f,hf⟩ := ent_patch (F := fun w => b.val w / a.val w) (fun z => by
    obtain ⟨g,hg,he⟩ := h z
    refine ⟨g,hg,?_⟩
    filter_upwards [he,ent_eventually_ne ha z] with w hw hw'
    rw [hw,mul_comm,mul_div_cancel_right₀ _ hw'])
  refine ⟨f, Subtype.ext (funext fun z => ?_)⟩
  apply ent_eq_punct (ent_an b z).continuousAt (ent_an (a*f) z).continuousAt
  filter_upwards [hf z,ent_eventually_ne ha z] with w hw hn
  change f.val w = b.val w / a.val w at hw
  rw [ent_val_mul,hw,mul_comm,div_mul_cancel₀ _ hn]

lemma ent_jet {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (n : ℕ) :
    ∃ (p : R) (h : ℂ → ℂ), AnalyticAt ℂ h z ∧
      (∀ᶠ w in 𝓝 z, g w = p.val w + (w-z)^n * h w) := by
  induction n generalizing g with
  | zero => exact ⟨0, g, hg, Eventually.of_forall (by simp)⟩
  | succ n ih =>
    let d := dslope g z
    have hd : AnalyticAt ℂ d z := by
      obtain ⟨p,hp⟩ := hg
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    obtain ⟨p,h,hh,hp⟩ := ih hd
    have hl : Differentiable ℂ (fun w : ℂ => w - z) := by fun_prop
    have hp' : Differentiable ℂ (fun w => g z + (w - z) * p.val w) :=
      (differentiable_const (c := g z)).add (hl.mul (ent_diff p))
    refine ⟨⟨_,hp'⟩, h, hh, ?_⟩
    filter_upwards [hp] with w hw
    have H : (w-z)*d w = g w - g z := by simpa [d, smul_eq_mul] using sub_smul_dslope g z w
    change g w = g z + (w-z)*p.val w + (w-z)^(n+1)*h w
    rw [pow_succ]
    linear_combination -H + (w-z)*hw

lemma ent_diag (n : ℕ) (p : ℂ [×n]→L[ℂ] ℂ) : Differentiable ℂ (fun z : ℂ => p (fun _ => z)) := by
  have H (z : ℂ) : p (fun _ => z) = z^n * p (fun _ => 1) := by
    simpa [smul_eq_mul] using p.map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
  rw [show (fun z : ℂ => p (fun _ => z)) = (fun z => z^n * p (fun _ => 1)) from funext H]
  fun_prop

lemma ent_approx {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball 0 (r * 2))) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : R, ∀ z ∈ ball (0 : ℂ) r, ‖F z - p.val z‖ ≤ ε := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  let r'' : ℝ≥0 := ⟨r * (3/2), by positivity⟩
  have hR : 0 < r'' := by change 0 < r * (3/2); positivity
  have hR' : (r' : ℝ≥0∞) < ↑r'' := by
    exact_mod_cast (show (r' : ℝ) < (r'' : ℝ) from by change r < r*(3/2); linarith)
  have hF' : DifferentiableOn ℂ F (closedBall 0 (r'' : ℝ)) :=
    hF.mono (closedBall_subset_ball (by change r*(3/2) < r*2; linarith))
  have hp := hF'.hasFPowerSeriesOnBall hR
  let p := cauchyPowerSeries F 0 r''
  have hu := (Metric.tendstoUniformlyOn_iff.mp (hp.tendstoUniformlyOn hR') ε hε)
  obtain ⟨n, hn⟩ := hu.exists
  have hdiff : Differentiable ℂ (p.partialSum n) := by
    unfold FormalMultilinearSeries.partialSum
    exact Differentiable.fun_sum fun i hi => ent_diag i (p i)
  refine ⟨⟨p.partialSum n, hdiff⟩, fun z hz => ?_⟩
  have hz' : z ∈ ball 0 (r' : ℝ) := hz
  exact le_of_lt (by simpa only [zero_add, dist_eq_norm] using hn z hz')

lemma ent_rational {p : R} {c w : ℂ} {n : ℕ} (hw : w ≠ c) :
    DifferentiableAt ℂ (fun v => p.val v / (v-c)^n) w := by
  have hl : DifferentiableAt ℂ (fun v : ℂ => (v-c)^n) w := by fun_prop
  exact (ent_diff p w).div hl (pow_ne_zero _ (sub_ne_zero.mpr hw))

set_option maxHeartbeats 800000 in
lemma ent_ml (D : Set ℂ) (hf : ∀ r, (D ∩ closedBall 0 r).Finite)
    (n : D → ℕ) (p : D → R) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, ∃ g, AnalyticAt ℂ g z ∧
      ∃ P : ℂ → ℂ, (∀ hz : z ∈ D, P = fun w => (p ⟨z,hz⟩).val w / (w-z)^(n ⟨z,hz⟩)) ∧
        (z ∉ D → P = 0) ∧ F =ᶠ[𝓝 z] (fun w => P w + g w) := by
  classical
  have hc : D.Countable := by
    have hv : D = ⋃ m : ℕ, D ∩ closedBall 0 (m : ℝ) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hx => let ⟨m, hm⟩ := exists_nat_ge ‖x‖; ⟨m,hx,hm⟩, fun ⟨m,hx,hm⟩ => hx⟩
    rw [hv]
    exact countable_iUnion fun m => (hf m).countable
  obtain ⟨e, he⟩ := D.countable_iff_exists_injective.mp hc
  let E : D → ℝ := fun i => (1/2) ^ e i
  have hE : Summable E := (summable_geometric_of_norm_lt_one (show ‖(1/2 : ℝ)‖ < 1 by norm_num)).comp_injective he
  let G : D → ℂ → ℂ := fun i w => (p i).val w / (w-i.val)^(n i)
  have hp' : ∀ i : D, ∃ q : R, ∀ w, ‖w‖ < ‖i.val‖/2 → ‖G i w - q.val w‖ ≤ E i := by
    intro i
    by_cases hi : ‖i.val‖ = 0
    · exact ⟨0, fun w hw => by rw [hi, zero_div] at hw; exact (not_lt_of_ge (norm_nonneg _) hw).elim⟩
    have hd : DifferentiableOn ℂ (G i) (ball 0 (‖i.val‖ / 2 * 2)) := by
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      apply ent_rational
      intro eq
      subst w
      simp [mem_ball, dist_zero_right] at hw
    obtain ⟨q,hq⟩ := ent_approx (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)) (by norm_num)) hd (by change 0 < (1/2 : ℝ)^e i; positivity)
    exact ⟨q, fun w hw => hq w (by simpa [mem_ball, dist_zero_right] using hw)⟩
  choose q hq using hp'
  let T : D → ℂ → ℂ := fun i w => G i w - (q i).val w
  refine ⟨fun w => ∑' i, T i w, ?_⟩
  intro z
  let r : ℝ := ‖z‖ + 1
  let B : Set D := {i | ‖i.val‖ ≤ 2*r}
  have hB : B.Finite := by
    have hh := (hf (2*r)).preimage (f := (Subtype.val : D → ℂ)) Subtype.val_injective.injOn
    convert hh using 1
    ext i
    simp [B, i.property, mem_closedBall, dist_zero_right]
  let U : Set ℂ := ball 0 r \ ((Subtype.val '' B) \ {z})
  have hU : IsOpen U := isOpen_ball.sdiff (((hB.image Subtype.val).sdiff : ((Subtype.val '' B) \ {z}).Finite).isClosed)
  have hzU : z ∈ U := by simp [U, r, mem_ball, dist_zero_right]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let S : Set ℂ := ball z (δ/2)
  have hcl : closedBall z (δ/2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  let V : D → ℂ → ℂ := fun i w => if i.val = z then 0 else T i w
  have hdiff (i : D) (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ (V i) w := by
    by_cases hi : i.val = z
    · simpa only [V, if_pos hi] using (differentiableAt_const (c := (0 : ℂ)) (x := w) : DifferentiableAt ℂ _ _)
    have hne : w ≠ i.val := by
      intro ewi
      have hw1 : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw.1
      have hab : i ∈ B := by change ‖i.val‖ ≤ 2*r; rw [← ewi]; dsimp [r] at *; linarith [norm_nonneg z]
      exact hw.2 ⟨⟨i,hab,ewi.symm⟩, fun hh => hi (ewi ▸ hh)⟩
    simpa only [V, if_neg hi] using (ent_rational (p := p i) (n := n i) hne).fun_sub (ent_diff (q i) w)
  have hbnd : ∀ i : D, ∃ C : ℝ, ∀ w ∈ closedBall z (δ/2), ‖V i w‖ ≤ C := by
    intro i
    obtain ⟨c,hc⟩ := (isCompact_closedBall z (δ/2)).bddAbove_image (continuous_norm.comp_continuousOn fun w hw => (hdiff i w (hcl hw)).continuousAt.continuousWithinAt)
    exact ⟨c, fun w hw => hc ⟨w,hw,rfl⟩⟩
  choose C hC using hbnd
  let u : D → ℝ := fun i => if i ∈ B then C i else E i
  have hu : Summable u := hE.congr_cofinite (show E =ᶠ[cofinite] u from
    (show ∀ᶠ i in cofinite, i ∉ B from hB.compl_mem_cofinite).mono fun i hi => by simp [u,hi])
  have hb (i : D) (w : ℂ) (hw : w ∈ S) : ‖V i w‖ ≤ u i := by
    have hw' : w ∈ closedBall z (δ/2) := ball_subset_closedBall hw
    by_cases hi : i ∈ B
    · simpa [u, hi] using hC i w hw'
    have hwr : ‖w‖ < r := by simpa [mem_ball,dist_zero_right] using (hcl hw').1
    have hir : 2*r < ‖i.val‖ := lt_of_not_ge hi
    rw [show u i = E i by simp [u,hi]]
    by_cases hiz : i.val = z
    · simp only [V, if_pos hiz, norm_zero]; dsimp [E]; positivity
    · simpa only [V, if_neg hiz] using hq i w (by linarith)
  have hd : DifferentiableOn ℂ (fun w => ∑' i, V i w) S :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun i w hw => (hdiff i w (hcl (ball_subset_closedBall hw))).differentiableWithinAt) isOpen_ball hb
  have hzS : S ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  have ha := hd.analyticAt hzS
  by_cases hz : z ∈ D
  · let j : D := ⟨z,hz⟩
    refine ⟨(fun w => (∑' i, V i w) - (q j).val w), ha.fun_sub (ent_an (q j) z), G j, fun _ => rfl, fun h => (h hz).elim, ?_⟩
    filter_upwards [hzS] with w hw
    have hs : Summable (fun i => V i w) := Summable.of_norm_bounded hu (fun i => hb i w hw)
    have hs' : HasSum (fun i : D => if i = j then T j w else 0) (T j w) := hasSum_ite_eq j _
    have heq (i : D) : V i w + (if i = j then T j w else 0) = T i w := by
      by_cases hi : i = j
      · subst i; simp [V,j]
      · have hh : i.val ≠ z := fun h => hi (Subtype.ext h)
        simp [V,hi,hh]
    have H : HasSum (fun i => T i w) ((∑' i, V i w) + T j w) := by
      convert hs.hasSum.add hs' using 1
      funext i
      exact (heq i).symm
    change (∑' i, T i w) = G j w + ((∑' i, V i w) - (q j).val w)
    rw [H.tsum_eq]
    dsimp [T]
    ring
  · refine ⟨_, ha, 0, fun h => (hz h).elim, fun _ => rfl, ?_⟩
    apply Eventually.of_forall
    intro w
    have hh (i : D) : i.val ≠ z := fun h => hz (h ▸ i.property)
    simp [V, hh]

lemma ent_interp (a : R) (ha : a ≠ 0) (y : ℂ → ℂ → ℂ) (hy : ∀ z, AnalyticAt ℂ (y z) z) :
    ∃ f : R, ∀ z, ∃ g, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝[≠] z, f.val w - y z w = a.val w * g w := by
  classical
  let D : Set ℂ := {z | a.val z = 0}
  have hnz : ∃ z, a.val z ≠ 0 := by
    by_contra! h
    exact ha (Subtype.ext (funext h))
  obtain ⟨z,hz⟩ := hnz
  have hc := (ent_anOn a).preimage_zero_mem_codiscrete hz
  have hD (r : ℝ) : (D ∩ closedBall 0 r).Finite := by
    have hm := (codiscreteWithin_mono (subset_univ (closedBall (0 : ℂ) r))) hc
    convert (isCompact_closedBall (0 : ℂ) r).finite_sdiff_of_mem_codiscreteWithin hm using 1
    ext w
    simp [D, and_comm]
  choose n v hv hv0 hav using fun i : D => ent_factor_local ha i.val
  have hY (i : D) : AnalyticAt ℂ (fun w => y i.val w / v i w) i.val :=
    (hy i.val).fun_div (hv i) (hv0 i)
  choose p t ht hp using fun i : D => ent_jet (hY i) (n i)
  obtain ⟨F,hF⟩ := ent_ml D hD n p
  have H (z : ℂ) : ∃ g, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝[≠] z, a.val w * F w - y z w = a.val w * g w := by
    obtain ⟨g,hg,P,hP,hP',hEq⟩ := hF z
    by_cases hz : z ∈ D
    · let i : D := ⟨z,hz⟩
      refine ⟨fun w => g w - t i w, hg.fun_sub (ht i), ?_⟩
      have hvn : ∀ᶠ w in 𝓝 z, v i w ≠ 0 := (hv i).continuousAt.eventually_ne (hv0 i)
      filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,
        (hav i).filter_mono nhdsWithin_le_nhds, (hp i).filter_mono nhdsWithin_le_nhds,
        hvn.filter_mono nhdsWithin_le_nhds, ent_ev_ne_punct z] with w he ha' hp' hv' hw
      change F w = P w + g w at he
      change a.val w = (w-z)^(n i) * v i w at ha'
      change y z w / v i w = (p i).val w + (w-z)^(n i) * t i w at hp'
      have hex := (div_eq_iff hv').mp hp'
      have hw' := pow_ne_zero (n i) (sub_ne_zero.mpr hw)
      rw [he,hP hz,ha',hex]
      field_simp
      <;> ring
    · have ha0 : a.val z ≠ 0 := hz
      refine ⟨fun w => g w - y z w / a.val w,
        hg.fun_sub ((hy z).fun_div (ent_an a z) ha0), ?_⟩
      have hne := (ent_an a z).continuousAt.eventually_ne ha0
      filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, hne.filter_mono nhdsWithin_le_nhds] with w hw hn
      change F w = P w + g w at hw
      rw [hw, hP' hz]
      change a.val w * (0 + g w) - y z w = a.val w * (g w - y z w / a.val w)
      rw [zero_add, mul_sub, mul_comm (a.val w) (_ / _), div_mul_cancel₀ _ hn]
  obtain ⟨f,hf⟩ := ent_patch (F := fun w => a.val w * F w) (fun z => by
    obtain ⟨g,hg,he⟩ := H z
    refine ⟨fun w => y z w + a.val w * g w, (hy z).fun_add ((ent_an a z).fun_mul hg), ?_⟩
    filter_upwards [he] with w hw
    linear_combination -hw)
  refine ⟨f, fun z => ?_⟩
  obtain ⟨g,hg,he⟩ := H z
  refine ⟨g,hg,?_⟩
  filter_upwards [hf z, he] with w hw h
  change f.val w = a.val w * F w at hw
  rwa [hw]

noncomputable abbrev entS := LinearMap.range (Algebra.linearMap R K)
abbrev entQ := K ⧸ entS
noncomputable abbrev entq : K →ₗ[R] entQ := Submodule.mkQ entS
noncomputable abbrev enti : R →+* K := algebraMap R K
lemma enti_inj : Function.Injective enti := IsFractionRing.injective R K
lemma enti_ne {a : R} (ha : a ≠ 0) : enti a ≠ 0 := (map_ne_zero_iff enti enti_inj).2 ha

lemma ent_comm {M : Type} [AddCommGroup M] [Module R M] {I : Ideal R} (g : I →ₗ[R] M) (a b : I) : (a : R) • g b = (b : R) • g a := by
  rw [← map_smul, ← map_smul]
  congr 1
  apply Subtype.ext
  exact mul_comm _ _

lemma ent_baer_K : Module.Injective R K := by
  apply Module.Baer.injective
  intro I g
  by_cases H : ∀ a : I, (a : R) = 0
  · refine ⟨0, fun x hx => ?_⟩
    have he : (⟨x, hx⟩ : I) = 0 := Subtype.ext (H ⟨x, hx⟩)
    simp [he]
  push Not at H
  obtain ⟨a, ha⟩ := H
  let y := g a / enti a
  refine ⟨LinearMap.toSpanSingleton R K y, fun x hx => ?_⟩
  have h := ent_comm g (⟨x,hx⟩ : I) a
  change x • g a = (a : R) • g ⟨x, hx⟩ at h
  change x • y = g ⟨x, hx⟩
  simp only [Algebra.smul_def] at h ⊢
  dsimp [y]
  rw [← mul_div_assoc, h, mul_comm, mul_div_cancel_right₀ _ (enti_ne ha)]

lemma ent_div_smul {a : R} (ha : a ≠ 0) (t : K) : a • (t / enti a) = t := by
  rw [Algebra.smul_def, mul_comm, div_mul_cancel₀ _ (enti_ne ha)]

noncomputable def entL (a : R) : R →ₗ[R] entQ :=
  LinearMap.toSpanSingleton R entQ (entq (1 / enti a))
lemma entL_apply (a x : R) : entL a x = entq (enti x / enti a) := by
  change x • entq (1 / enti a) = _
  rw [← map_smul, Algebra.smul_def, mul_one_div]
lemma entL_ker {a : R} (ha : a ≠ 0) {x : R} : entL a x = 0 ↔ a ∣ x := by
  rw [entL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    change enti y = enti x / enti a at hy
    refine ⟨y, enti_inj ?_⟩
    rw [map_mul, hy, mul_comm, div_mul_cancel₀ _ (enti_ne ha)]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    change enti y = enti (a*y) / enti a
    rw [map_mul, mul_comm, mul_div_cancel_right₀ _ (enti_ne ha)]
lemma entL_range {a : R} (ha : a ≠ 0) {y : entQ} (hy : a • y = 0) : ∃ x, entL a x = y := by
  obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective entS y
  have H : entq (a • t) = 0 := by rwa [map_smul]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at H
  obtain ⟨x,hx⟩ := H
  rw [Algebra.smul_def] at hx
  change enti x = enti a * t at hx
  use x
  rw [entL_apply, hx, mul_comm, mul_div_cancel_right₀ _ (enti_ne ha)]

lemma ent_local_step {I : Ideal R} (g : I →ₗ[R] entQ) (a : I)
    (ha : (a : R) ≠ 0) (hga : g a = 0) (u : I → R) (hu : ∀ b, entL a (u b) = g b)
    (z : ℂ) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ ∀ b : I, ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧
      (∀ᶠ w in 𝓝[≠] z, (u b).val w - b.val.val w * y w = a.val.val w * h w) := by
  classical
  let l := entLin z
  let P : ℕ → Prop := fun n => ∃ b : I, ∃ v : R, v.val z ≠ 0 ∧ b.val = l^n*v
  have hex : ∃ n, P n := by
    obtain ⟨n,v,hv,he⟩ := ent_factor ha z
    exact ⟨n,a,v,hv,he⟩
  let m := Nat.find hex
  obtain ⟨d,D,hD,hd⟩ := Nat.find_spec hex
  have hf (b : I) : ∃ B : R, b.val = l^m*B := by
    by_cases hb : b.val = 0
    · exact ⟨0, by rw [hb, mul_zero]⟩
    obtain ⟨k,v,hv,he⟩ := ent_factor hb z
    have hk : m ≤ k := Nat.find_min' hex ⟨b,v,hv,he⟩
    refine ⟨l^(k-m)*v, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, ← he]
  obtain ⟨A,hA⟩ := hf a
  have hr (b : I) (B : R) (hB : b.val = l^m*B) : D • g b = B • g d := by
    rw [← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    show D * b.val = B * d.val
    rw [hB, hd]
    ring
  have hkill : entL a (A*u d) = 0 := by
    change entL a (A • u d) = 0
    rw [map_smul, hu, ← hr a A hA, hga, smul_zero]
  obtain ⟨c,hc⟩ := (entL_ker ha).mp hkill
  have hA' : A ≠ 0 := by
    intro h
    apply ha
    rw [hA,h,mul_zero]
  have huc : u d = l^m*c := by
    apply mul_left_cancel₀ hA'
    calc
      A * u d = a.val * c := hc
      _ = A * (l^m*c) := by rw [hA]; ring
  let y : ℂ → ℂ := fun w => c.val w / D.val w
  have hy : AnalyticAt ℂ y z := (ent_an c z).fun_div (ent_an D z) hD
  refine ⟨y,hy,fun b => ?_⟩
  obtain ⟨B,hB⟩ := hf b
  have hdiff : entL a (D*u b-B*u d) = 0 := by
    change entL a (D • u b - B • u d) = 0
    rw [map_sub, map_smul, map_smul, hu, hu, hr b B hB, sub_self]
  obtain ⟨v,hv⟩ := (entL_ker ha).mp hdiff
  refine ⟨fun w => v.val w / D.val w, (ent_an v z).fun_div (ent_an D z) hD, ?_⟩
  have hn : ∀ᶠ w in 𝓝 z, D.val w ≠ 0 := (ent_an D z).continuousAt.eventually_ne hD
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with w hw
  have H := congrArg (fun f : R => f.val w) hv
  change D.val w * (u b).val w - B.val w * (u d).val w = a.val.val w * v.val w at H
  have HB : b.val.val w = (l^m).val w * B.val w := congrArg (fun f : R => f.val w) hB
  have HC : (u d).val w = (l^m).val w * c.val w := congrArg (fun f : R => f.val w) huc
  rw [HC] at H
  dsimp [y]
  rw [HB]
  field_simp
  linear_combination H

lemma ent_baer_Q : Module.Injective R entQ := by
  classical
  apply Module.Baer.injective
  intro I g
  by_cases H : ∀ a : I, (a : R) = 0
  · refine ⟨0, fun x hx => ?_⟩
    have he : (⟨x,hx⟩ : I) = 0 := Subtype.ext (H ⟨x,hx⟩)
    simp [he]
  push Not at H
  obtain ⟨a,ha⟩ := H
  obtain ⟨t,ht⟩ := Submodule.mkQ_surjective entS (g a)
  let y₀ : entQ := entq (t / enti a)
  let g₀ : I →ₗ[R] entQ := (LinearMap.toSpanSingleton R entQ y₀).comp I.subtype
  let g' := g - g₀
  have hga : g' a = 0 := by
    change g a - (a : R) • y₀ = 0
    rw [← ht, ← map_smul, ent_div_smul ha]
    exact sub_self _
  have hg' (b : I) : (a : R) • g' b = 0 := by rw [ent_comm, hga, smul_zero]
  choose u hu using fun b : I => entL_range ha (hg' b)
  choose y hy hh using fun z : ℂ => ent_local_step g' a ha hga u hu z
  obtain ⟨f,hf⟩ := ent_interp a ha y hy
  have hg'f (b : I) : g' b = (b : R) • entL a f := by
    have hd : (a : R) ∣ u b - (b : R)*f := by
      apply ent_dvd_of_local ha
      intro z
      obtain ⟨v,hv,hev⟩ := hh z b
      obtain ⟨s,hs,hes⟩ := hf z
      refine ⟨fun w => v w - b.val.val w * s w, hv.fun_sub ((ent_an b.val z).fun_mul hs), ?_⟩
      filter_upwards [hev, hes] with w hw hw'
      change (u b).val w - b.val.val w * f.val w = a.val.val w * (v w - b.val.val w * s w)
      linear_combination hw - b.val.val w * hw'
    have hz := (entL_ker ha).mpr hd
    change entL a (u b - (b : R) • f) = 0 at hz
    rw [map_sub, map_smul, hu, sub_eq_zero] at hz
    exact hz
  refine ⟨LinearMap.toSpanSingleton R entQ (y₀ + entL a f), fun x hx => ?_⟩
  have h := hg'f (⟨x,hx⟩ : I)
  change g ⟨x,hx⟩ - x • y₀ = x • entL a f at h
  change x • (y₀ + entL a f) = g ⟨x,hx⟩
  rw [smul_add, ← h]
  abel

lemma ent_essential (N : Submodule R K) (hN : N ≠ ⊥) : N ⊓ entS ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) x
  have hb' : enti b ≠ 0 := enti_ne (nonZeroDivisors.ne_zero hb)
  have hxa : b • x = enti a := by
    rw [Algebra.smul_def, ← hab, mul_comm, div_mul_cancel₀ _ hb']
  intro he
  have hmem : b • x ∈ N ⊓ entS := ⟨N.smul_mem b hx, ⟨a, hxa.symm⟩⟩
  rw [he, Submodule.mem_bot, Algebra.smul_def] at hmem
  exact (mul_ne_zero hb' hx0) hmem

end OMA.S_mo_324216

open OMA.S_mo_324216 in
theorem OMA.solution : type_of% @OMA.S_mo_324216.main := by
  change Function.Injective enti ∧ Function.Exact (Algebra.linearMap R K) entq ∧
    Function.Surjective entq ∧ Module.Injective R K ∧ Module.Injective R entQ ∧ _
  exact ⟨enti_inj, LinearMap.exact_iff.mpr (Submodule.ker_mkQ entS),
    Submodule.mkQ_surjective entS, ent_baer_K, ent_baer_Q, ent_essential⟩