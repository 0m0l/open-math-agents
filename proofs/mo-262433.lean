import OMAStatements.S_mo_262433

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433
open scoped Manifold
theorem dissipation : gradientEnergy := by
  intro V _ _ H _ I M _ _ f speed g df D normPair γ curve t
  have hc := (D (γ t)).comp t (curve t)
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hc.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro s
  change ℝ at s
  change df (γ t) (s • -g (γ t)) = s • (-(speed (γ t))^2)
  rw [map_smul,map_neg,normPair]
end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Set MeasureTheory Filter Metric
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] {f slope : X → ℝ} {flow : ℝ → X → X}
variable (D : Descent f slope flow)
include D

theorem barrierExists [CompactSpace X] {p : X} (hp : isolatedMin f slope p) :
    ∃ r b, barrier f slope p r b := by
  obtain ⟨_,R,hR,h⟩ := hp
  have K : IsCompact (sphere p R) := isClosed_sphere.isCompact
  have uniq (x : X) (hx : dist x p ≤ R) (hc : slope x = 0) : x = p := by
    by_contra hn
    exact (h x (dist_pos.mpr hn) hx).2 hc
  by_cases ne : (sphere p R).Nonempty
  · obtain ⟨z,hz,hzmin⟩ := K.exists_isMinOn ne D.potential.continuousOn
    have d : dist z p = R := hz
    refine ⟨R,f z,hR,(h z (d ▸ hR) d.le).1,?_,fun x hx _ hc => uniq x hx hc⟩
    exact fun x hx => hzmin hx
  · refine ⟨R,f p+1,hR,by linarith,?_,fun x hx _ hc => uniq x hx hc⟩
    exact fun x hx => (ne ⟨x,hx⟩).elim

theorem decreases (x : X) : Antitone (fun t => f (flow t x)) :=
  antitone_of_hasDerivAt_nonpos (D.energy x) fun _ => neg_nonpos.mpr (sq_nonneg _)

theorem stays {p x : X} {r b : ℝ} (B : barrier f slope p r b)
    (hx : x ∈ seed f p r b) {t : ℝ} (ht : 0 ≤ t) : flow t x ∈ seed f p r b := by
  have en (s : ℝ) (hs : 0 ≤ s) : f (flow s x) < b := by
    exact lt_of_le_of_lt (by simpa only [D.atZero] using decreases D x hs) hx.2
  refine ⟨?_,en t ht⟩
  change dist (flow t x) p < r
  by_contra! h
  have C : Continuous (fun s => dist (flow s x) p) := (D.path x).dist continuous_const
  have start : dist (flow 0 x) p ≤ r := by simpa only [D.atZero] using (mem_ball.mp hx.1).le
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht C.continuousOn (show r ∈ _ from ⟨start,h⟩)
  exact (not_lt_of_ge (B.2.2.1 _ eq)) (en s hs.1)

theorem attracted {p x : X} {r b : ℝ} (B : barrier f slope p r b)
    (hx : x ∈ seed f p r b) : x ∈ basin flow p := by
  obtain ⟨y,hcrit,hy⟩ := D.criticalLimit x
  have yd : dist y p ≤ r := le_of_tendsto (hy.dist tendsto_const_nhds) <|
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => (mem_ball.mp (stays D B hx ht).1).le
  have ye : f y ≤ f x := le_of_tendsto (D.potential.continuousAt.tendsto.comp hy) <|
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => by simpa only [D.atZero,Function.comp_apply] using decreases D x ht
  exact B.2.2.2 y yd (lt_of_le_of_lt ye hx.2) hcrit ▸ hy

theorem forwardBasin (s : ℝ) (x p : X) : flow s x ∈ basin flow p ↔ x ∈ basin flow p := by
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  constructor
  · intro h
    have H := h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    simpa only [Function.comp_def,id_eq,← D.addTime,neg_add_cancel_right,neg_add_cancel_right,
      add_neg_cancel_right,sub_add_cancel] using H
  · intro h
    have H := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    simpa only [Function.comp_def,id_eq,D.addTime] using H

theorem nested {p : X} {r b : ℝ} (B : barrier f slope p r b) :
    Monotone (entry flow f p r b) := by
  intro m n h x hx
  change flow m x ∈ seed f p r b at hx
  have tm : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have E := stays D B hx (t := (n:ℝ)-m) (sub_nonneg.mpr tm)
  change flow n x ∈ seed f p r b
  simpa only [← D.addTime,sub_add_cancel] using E

theorem membership {p : X} {r b : ℝ} (B : barrier f slope p r b) :
    (⋃ n,entry flow f p r b n) = basin flow p := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (forwardBasin D n x p).mp (attracted D B hn)
  · intro hx
    have h : Tendsto (fun n : ℕ => flow n x) atTop (𝓝 p) :=
      (show Tendsto _ _ _ from hx).comp tendsto_natCast_atTop_atTop
    have O : IsOpen (seed f p r b) := isOpen_ball.inter (isOpen_Iio.preimage D.potential)
    have mem : p ∈ seed f p r b := ⟨mem_ball_self B.1,B.2.1⟩
    obtain ⟨n,hn⟩ := (h.eventually (O.mem_nhds mem)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩

end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Set MeasureTheory Filter Metric
open scoped ENNReal Topology

theorem measureBounds : volumeEstimate := by
  intro X _ _ _ _ μ _ f slope flow D
  refine ⟨fun _ h => barrierExists D h,?_,?_⟩
  · intro p r b B
    have eq := membership D B
    refine ⟨nested D B,eq,?_,?_⟩
    · intro n
      rw [← eq]
      exact measure_mono (subset_iUnion _ n)
    · rw [← eq]
      exact tendsto_measure_iUnion_atTop (nested D B)
  · intro k p r b inj B
    let E := fun (i : Fin k) n => entry flow f (p i) (r i) (b i) n
    let U := fun n => (⋃ i,E i n)ᶜ
    have inc (i : Fin k) : Monotone (E i) := nested D (B i)
    have sub (i : Fin k) (n : ℕ) : E i n ⊆ basin flow (p i) := by
      rw [← membership D (B i)]
      exact subset_iUnion _ n
    have op (i : Fin k) (n : ℕ) : IsOpen (E i n) :=
      (isOpen_ball.inter (isOpen_Iio.preimage D.potential)).preimage (D.slice n)
    have decr : Antitone U := by
      intro m n h x hx hm
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      exact hx (mem_iUnion.mpr ⟨i,inc i h hi⟩)
    have allU : (⋂ n,U n) = (⋃ i,basin flow (p i))ᶜ := by
      ext x
      simp only [U,E,mem_iInter,mem_compl_iff,mem_iUnion,← membership D (B _)]
      aesop
    constructor
    · intro i n
      apply le_trans (measure_mono (t := E i n ∪ U n) ?_) (measure_union_le _ _)
      intro x hx
      by_cases hi : x ∈ E i n
      · exact Or.inl hi
      · right
        intro hu
        obtain ⟨j,hj⟩ := mem_iUnion.mp hu
        have eq : p i = p j := tendsto_nhds_unique hx (sub j n hj)
        exact hi (inj eq ▸ hj)
    · rw [← allU]
      apply tendsto_measure_iInter_atTop (s := U) _ decr
      · exact ⟨0,measure_ne_top μ _⟩
      · intro n
        exact ((isOpen_iUnion (fun i => op i n)).measurableSet.compl).nullMeasurableSet

end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Real Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

theorem localEstimate : localVolumeEstimate := by
  intro X _ _ μ f slope flow D p r b s L B hL hs gap control
  suffices inc : ball p s ⊆ basin flow p from ⟨inc,measure_mono inc⟩
  intro x hx
  obtain ⟨γ,v,w,h0,h1,v0,H⟩ := control x hx
  let C := L * dist x p^2
  have H0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have H1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have C0 : ContinuousOn v (Icc 0 1) := fun t ht => (H t ht).2.1.continuousAt.continuousWithinAt
  have lin (t : ℝ) (ht : t ∈ Icc 0 1) : v t ≤ C*t := by
    have est := (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le C0
      (fun z hz => (H z (interior_subset hz)).2.1.differentiableAt.differentiableWithinAt)
      (C := C) (fun z hz => by rw [(H z (interior_subset hz)).2.1.deriv]; exact (H z (interior_subset hz)).2.2)
      0 H0 t ht ht.1
    simpa [v0] using est
  let e := fun t => f (γ t) - C*t^2/2
  have de (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt e (v t-C*t) t := by
    apply ((H t ht).1.sub ((((hasDerivAt_id t).pow 2).const_mul C).div_const 2)).congr_deriv
    simp; ring
  have anti : AntitoneOn e (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (de t ht).continuousAt.continuousWithinAt)
      (fun t ht => (de t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (lin t (interior_subset ht)))
  have diff := anti H0 H1 zero_le_one
  simp only [e,h0,h1,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero] at diff
  have md : dist x p < s := mem_ball.mp hx
  have sqd : dist x p ^ 2 ≤ s^2 := by nlinarith [sq_nonneg (s-dist x p),dist_nonneg (x := x) (y := p),mul_nonneg (sub_nonneg.mpr md.le) (dist_nonneg (x := x) (y := p))]
  have mC : C ≤ L*s^2 := mul_le_mul_of_nonneg_left sqd hL
  exact attracted D B ⟨mem_ball.mpr (md.trans_le hs),by change f x < b; linarith⟩
end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Real Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

theorem df (a x : ℝ) : HasDerivAt (potential a) (slope1 a x) x := by
  unfold potential slope1
  apply (((hasDerivAt_const x ((1-a)^2)).sub (((Real.hasDerivAt_cos x).sub_const a).pow 2)).div_const (2*(1-a))).congr_deriv
  rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  ring

theorem ddf (a x : ℝ) : HasDerivAt (slope1 a) (curve2 a x) x := by
  unfold slope1 curve2
  apply ((((Real.hasDerivAt_cos x).sub_const a).mul (Real.hasDerivAt_sin x)).div_const (1-a)).congr_deriv
  ring

theorem cosBounds {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) : -1 < cos θ ∧ cos θ < 1 := by
  constructor
  · simpa only [Real.cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  · simpa only [Real.cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ.2.le hθ.1

theorem nondegenerate {a x : ℝ} (ha : -1 < a ∧ a < 1) (h : slope1 a x = 0) :
    curve2 a x ≠ 0 := by
  have hn : 1-a ≠ 0 := by linarith [ha.2]
  simp only [slope1,div_eq_zero_iff,hn,or_false,mul_eq_zero,sub_eq_zero] at h
  rw [curve2,ne_eq,div_eq_zero_iff]
  have trig := Real.sin_sq_add_cos_sq x
  rcases h with hc|hs
  · rw [hc]
    simp only [sub_self,zero_mul,zero_sub,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)]
    rintro (eq|eq)
    · rw [eq,hc] at trig
      nlinarith [mul_pos (by linarith [ha.1] : 0 < 1+a) (by linarith [ha.2] : 0 < 1-a)]
    · exact hn eq
  · rw [hs] at trig ⊢
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_add] at trig ⊢
    rintro (eq|eq)
    · rcases mul_eq_zero.mp eq with e|e
      · have : cos x = a := sub_eq_zero.mp e
        rw [this] at trig
        nlinarith [mul_pos (by linarith [ha.1] : 0 < 1+a) (by linarith [ha.2] : 0 < 1-a)]
      · rw [e] at trig
        norm_num at trig
    · exact hn eq

theorem lipSlope (a : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (slope1 a) := by
  have per : Function.Periodic (fun x => ‖curve2 a x‖) (2*π) := by
    intro x; simp [curve2,Real.cos_periodic x,Real.sin_periodic x]
  have cont : Continuous (fun x => ‖curve2 a x‖) := by unfold curve2; fun_prop
  have h := (per.isBounded_of_continuous (by positivity) cont).bddAbove
  obtain ⟨C,hC⟩ := h
  refine ⟨Real.toNNReal C,lipschitzWith_of_nnnorm_deriv_le (fun x => (ddf a x).differentiableAt) ?_⟩
  intro x
  rw [(ddf a x).deriv]
  exact_mod_cast ((hC (mem_range_self x)).trans (Real.le_coe_toNNReal _))

theorem equilibrium {a e : ℝ} {u : ℝ → ℝ} (du : ∀ t, HasDerivAt u (-slope1 a (u t)) t)
    (he : slope1 a e = 0) {t : ℝ} (hit : u t = e) : u = fun _ => e := by
  obtain ⟨K,hK⟩ := lipSlope a
  apply ODE_solution_unique_univ (v := fun _ y => -slope1 a y) (s := fun _ => univ)
    (t₀ := t) (fun _ => hK.neg.lipschitzOnWith) (fun s => ⟨du s,trivial⟩) _ hit
  exact fun s => ⟨by simpa only [he,neg_zero] using hasDerivAt_const s e,trivial⟩

theorem boundSide {a e : ℝ} {u : ℝ → ℝ} (du : ∀ t, HasDerivAt u (-slope1 a (u t)) t)
    (he : slope1 a e = 0) :
    (u 0 < e → ∀ t, u t < e) ∧ (e < u 0 → ∀ t, e < u t) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have avoid (hna : u 0 ≠ e) : e ∉ range u := by
    rintro ⟨s,hs⟩
    exact hna (congrFun (equilibrium du he hs) 0)
  constructor
  · intro h t
    by_contra! h'
    exact avoid h.ne (intermediate_value_univ 0 t hc ⟨h.le,h'⟩)
  · intro h t
    by_contra! h'
    exact avoid h.ne' (intermediate_value_univ t 0 hc ⟨h',h.le⟩)

theorem criticalAtLimit {u v : ℝ → ℝ} {b : ℝ} (du : ∀ t, HasDerivAt u (v (u t)) t)
    (cv : Continuous v) (hu : Tendsto u atTop (𝓝 b)) : v b = 0 := by
  have derivs (n : ℕ) : ∃ c ∈ Ioo (n:ℝ) (n+1), v (u c) = u (n+1)-u n := by
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope u (fun t => v (u t))
      (show (n:ℝ) < n+1 by linarith) ((continuous_iff_continuousAt.mpr fun t => (du t).continuousAt).continuousOn)
      (fun t _ => du t)
    exact ⟨c,hc,by simpa using hd⟩
  choose c hc he using derivs
  have natLim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have cl : Tendsto c atTop atTop := tendsto_atTop_mono (fun n => (hc n).1.le) natLim
  have l := cv.continuousAt.tendsto.comp (hu.comp cl)
  have l' := (hu.comp (tendsto_atTop_add_const_right atTop (1:ℝ) natLim)).sub (hu.comp natLim)
  simp only [sub_self] at l'
  exact tendsto_nhds_unique l (l'.congr (fun n => (he n).symm))

end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Real Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology Manifold
theorem globalPaths (a : ℝ) : ∃ flow : ℝ → ℝ → ℝ, (∀ x, flow 0 x = x) ∧
    ∀ x t, HasDerivAt (fun s => flow s x) (-slope1 a (flow t x)) t := by
  let v : ℝ → ℝ := fun x => -slope1 a x
  have sm : ContDiff ℝ 1 v := by unfold v slope1; fun_prop
  have period : Function.Periodic (fun x => ‖v x‖) (2*π) := by
    intro x; simp [v,slope1,Real.cos_periodic x,Real.sin_periodic x]
  obtain ⟨C,hC⟩ := (period.isBounded_of_continuous (by positivity) sm.continuous.norm).bddAbove
  let L := Real.toNNReal C
  have bound (z : ℝ) : ‖v z‖ ≤ L := (hC (mem_range_self z)).trans (Real.le_coe_toNNReal _)
  obtain ⟨K,hK⟩ := lipSlope a
  have localPath (x : ℝ) : ∃ γ : ℝ → ℝ, γ 0 = x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ)) γ v (Ioo (-1) 1) := by
    let t0 : Icc (-1:ℝ) 1 := ⟨0,by norm_num⟩
    have ode : IsPicardLindelof (fun _ => v) t0 x L 0 L K :=
      ⟨fun _ _ => hK.neg.lipschitzOnWith,fun _ _ => continuousOn_const,
       fun _ _ z _ => bound z,by simp [t0]⟩
    obtain ⟨γ,hx,hd⟩ := ode.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨γ,hx,fun t ht => ?_⟩
    have der := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasMFDerivAt_iff_hasFDerivAt.mpr der.hasFDerivAt).hasMFDerivWithinAt
  have glob (x : ℝ) : ∃ γ : ℝ → ℝ, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
    obtain ⟨γ,hx,hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓘(ℝ,ℝ))
      (v := v) (contMDiff_vectorSpace_iff_contDiff.mpr sm) (by norm_num : (0:ℝ)<1) localPath x
    exact ⟨γ,hx,fun t => hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (hγ t))⟩
  choose γ hi hd using glob
  exact ⟨fun t x => γ x t,hi,hd⟩
end MorseBasin
end

noncomputable section
namespace MorseBasin
open OMA.S_mo_262433 Real Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

theorem positivePath {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) {u : ℝ → ℝ}
    (du : ∀ t, HasDerivAt u (-slope1 (cos θ) (u t)) t) (hx : u 0 ∈ Ioo 0 θ) :
    Tendsto u atTop (𝓝 0) := by
  have one := (cosBounds hθ).2
  have lo := (boundSide du (e := 0) (by simp [slope1])).2 hx.1
  have hi := (boundSide du (e := θ) (by simp [slope1])).1 hx.2
  have sign (x : ℝ) (hp : x ∈ Ioo 0 θ) : 0 < slope1 (cos θ) x := by
    exact div_pos (mul_pos (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hp.1.le hθ.2.le hp.2))
      (Real.sin_pos_of_pos_of_lt_pi hp.1 (hp.2.trans hθ.2))) (sub_pos.mpr one)
  have ant : Antitone u := antitone_of_hasDerivAt_nonpos du (fun t => neg_nonpos.mpr (sign _ ⟨lo t,hi t⟩).le)
  have lb : BddBelow (range u) := ⟨0,by rintro _ ⟨t,rfl⟩; exact (lo t).le⟩
  let L := ⨅ t,u t
  have lim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf ant lb
  have Llo : 0 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun t => (lo t).le)
  have Lhi : L < θ := (ciInf_le lb 0).trans_lt hx.2
  have zero := criticalAtLimit (v := fun y => -slope1 (cos θ) y) du (by unfold slope1; fun_prop) lim
  have eq : L = 0 := by
    by_contra hn
    exact (ne_of_lt (neg_neg_of_pos (sign L ⟨lt_of_le_of_ne Llo (Ne.symm hn),Lhi⟩))) zero
  simpa only [eq] using lim

theorem classify {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) {u : ℝ → ℝ}
    (du : ∀ t, HasDerivAt u (-slope1 (cos θ) (u t)) t) :
    Tendsto u atTop (𝓝 0) ↔ u 0 ∈ Ioo (-θ) θ := by
  have e1 : slope1 (cos θ) θ = 0 := by simp [slope1]
  have e2 : slope1 (cos θ) (-θ) = 0 := by simp [slope1]
  constructor
  · intro l
    constructor
    · by_contra! h
      rcases h.lt_or_eq with hl|he
      · have al := (boundSide du e2).1 hl
        have := le_of_tendsto l (Eventually.of_forall fun t => (al t).le)
        linarith [hθ.1]
      · have c := equilibrium du e2 he
        rw [c] at l
        have := tendsto_nhds_unique l tendsto_const_nhds
        linarith [hθ.1]
    · by_contra! h
      rcases h.lt_or_eq with hl|he
      · have al := (boundSide du e1).2 hl
        have := ge_of_tendsto l (Eventually.of_forall fun t => (al t).le)
        linarith [hθ.1]
      · have c := equilibrium du e1 he.symm
        rw [c] at l
        have := tendsto_nhds_unique l tendsto_const_nhds
        linarith [hθ.1]
  · intro h
    rcases lt_trichotomy (u 0) 0 with neg|eq|pos
    · have dd (t : ℝ) : HasDerivAt (fun s => -u s) (-slope1 (cos θ) (-u t)) t := by
        apply (du t).neg.congr_deriv
        simp [slope1,neg_div]
      have l := positivePath hθ dd (show -u 0 ∈ Ioo 0 θ from ⟨by linarith, by linarith [h.1]⟩)
      simpa using l.neg
    · rw [equilibrium du (e := 0) (by simp [slope1]) eq]
      exact tendsto_const_nhds
    · exact positivePath hθ du ⟨pos,h.2⟩

theorem circleResult : circleEstimate := by
  intro θ hθ
  have ne : 1 - cos θ ≠ 0 := sub_ne_zero.mpr (cosBounds hθ).2.ne'
  refine ⟨fun x => by simp [potential,Real.cos_periodic x],
    fun x => ⟨df _ _,ddf _ _,nondegenerate (cosBounds hθ)⟩,
    by simp [potential],by simp [slope1],by simp [curve2,ne],?_⟩
  intro flow init law
  have A : Icc (-π) π ∩ basin flow 0 = Ioo (-θ) θ := by
    ext x
    have H := classify hθ (law x)
    rw [init] at H
    constructor
    · exact fun h => H.mp h.2
    · exact fun h => ⟨⟨by linarith [h.1,hθ.2],by linarith [h.2,hθ.2]⟩,H.mpr h⟩
  refine ⟨A,?_⟩
  rw [A,Real.volume_real_Ioo_of_le (by linarith [hθ.1])]
  ring

end MorseBasin
end

theorem OMA.solution : type_of% @OMA.S_mo_262433.main :=
  ⟨MorseBasin.dissipation,MorseBasin.measureBounds,MorseBasin.localEstimate,
    MorseBasin.globalPaths,MorseBasin.circleResult⟩
