import OMAStatements.S_mo_133983

open Set Filter Topology Real OMA.S_mo_133983.Parabolic
private theorem periodicMax {P T : ℝ} (hp : 0 < P) (ht : 0 ≤ T)
    (W : ℝ → ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => W q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (univ ×ˢ univ)))
    (per : ∀ t ∈ Icc 0 T, ∀ x y, W t (x+P) (y+P) = W t x y)
    (far : ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 T, ∀ x y, D ≤ x-y → W t x y ≤ 0)
    (pos : ∃ t ∈ Icc 0 T, ∃ x y, y ≤ x ∧ 0 < W t x y) :
    ∃ t ∈ Icc 0 T, ∃ x y, y ≤ x ∧ 0 < W t x y ∧
      ∀ s ∈ Icc 0 T, ∀ a b, b ≤ a → W s a b ≤ W t x y := by
  obtain ⟨D, hd, hfar⟩ := far
  let S := Icc 0 T ×ˢ (Icc 0 D ×ˢ Icc 0 P)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hn : S.Nonempty :=
    ⟨(0, 0, 0), ⟨le_rfl, ht⟩, ⟨le_rfl, hd.le⟩, ⟨le_rfl, hp.le⟩⟩
  have hmap : Continuous (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.2)) := by
    fun_prop
  have hw : ContinuousOn (fun q : ℝ × ℝ × ℝ => W q.1 (q.2.1 + q.2.2) q.2.2) S :=
    hc.comp hmap.continuousOn fun q hq => ⟨hq.1, mem_univ _, mem_univ _⟩
  obtain ⟨⟨t, d, y⟩, hm, hmax⟩ := hS.exists_isMaxOn hn hw
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) (a b : ℝ) (hab : b ≤ a)
      (ha : 0 < W s a b) : W s a b ≤ W t (d + y) y := by
    have hD : a - b < D := lt_of_not_ge fun h => ha.not_ge (hfar s hs a b h)
    have hper : Function.Periodic (fun z => W s (a - b + z) z) P := by
      intro z
      simp only [← add_assoc, per s hs]
    obtain ⟨z, hz, he⟩ := hper.exists_mem_Ico₀ hp b
    change W s (a - b + b) b = W s (a - b + z) z at he
    rw [sub_add_cancel] at he
    rw [he]
    have hmem : (s, a - b, z) ∈ S :=
      ⟨hs, ⟨sub_nonneg.mpr hab, hD.le⟩, ⟨hz.1, hz.2.le⟩⟩
    exact (isMaxOn_iff.mp hmax) _ hmem
  obtain ⟨s, hs, a, b, hab, ha⟩ := pos
  have hpos := ha.trans_le (bound s hs a b hab ha)
  have hdn : 0 ≤ d := hm.2.1.1
  refine ⟨t, hm.1, d + y, y, le_add_of_nonneg_left hdn, hpos, ?_⟩
  intro r hr x z hxz
  rcases le_or_gt (W r x z) 0 with hh | hh
  · exact hh.trans hpos.le
  · exact bound r hr x z hxz hh


private theorem leftMax {f : ℝ → ℝ} {t l : ℝ} (ht : 0 < t)
    (h : HasDerivAt f l t) (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ l := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with s (hs : s < t) (hs' : 0 < s)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs'.le,hs.le⟩)) (sub_nonpos.mpr hs.le)

private theorem rightMax {f : ℝ → ℝ} {t l : ℝ}
    (h : HasDerivAt f l t) (hm : ∀ s, t ≤ s → f s ≤ f t) : l ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm s hs.le)) (sub_nonneg.mpr hs.le)

private theorem second {f : ℝ → ℝ} {x r : ℝ} (hm : IsLocalMax f x)
    (hc : ContinuousAt f x) (h : HasDerivAt (deriv f) r x) : r ≤ 0 := by
  by_contra! hr
  have hmin := isLocalMin_of_deriv_deriv_pos (h.deriv.symm ▸ hr : deriv (deriv f) x > 0)
    hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm,hmin] with y hy hz using le_antisymm hy hz
  have he' : deriv f =ᶠ[𝓝 x] deriv (fun _ : ℝ => f x) := he.deriv
  have hz := he'.deriv_eq
  simp [h.deriv] at hz
  linarith

private theorem contact {f g : ℝ → ℝ} {x q r : ℝ}
    (hf : Differentiable ℝ f) (hf' : HasDerivAt (deriv f) r x)
    (hg : ∀ z, HasDerivAt g q z)
    (hm : IsLocalMax (fun z => exp (f z) - 1 - g z) x) :
    exp (f x) * deriv f x = q ∧ r + (deriv f x)^2 ≤ 0 := by
  have h z := (((hf z).hasDerivAt.exp.sub_const 1).sub (hg z))
  refine ⟨sub_eq_zero.mp (hm.hasDerivAt_eq_zero (h x)), ?_⟩
  have hd := (((hf x).hasDerivAt.exp.mul hf').sub_const q)
  have hh := second hm (h x).continuousAt
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun z => (h z).deriv))
  apply nonpos_of_mul_nonpos_right _ (exp_pos (f x))
  linarith

private theorem dataBound {P : ℝ} {g : ℝ → ℝ} (hp : 0 < P) (hg : Data P g) :
    ∃ R : ℝ, 0 < R ∧ (∀ x, |g x| ≤ R) ∧ (∀ x, |deriv g x| ≤ R) := by
  have dp : Function.Periodic (deriv g) P := by
    intro x
    have h := ((hg.2.differentiable one_ne_zero) (x+P)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const P)
    simpa [Function.comp_def, hg.1 _] using h.deriv.symm
  have bd (f : ℝ → ℝ) (p : Function.Periodic f P) (c : Continuous f) :
      ∃ R : ℝ, ∀ x, |f x| ≤ R := by
    obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (K := Icc 0 P) c.abs.continuousOn
    refine ⟨R, fun x => ?_⟩
    obtain ⟨y,hy,e⟩ := p.exists_mem_Ico₀ hp x
    rw [e]
    exact hR ⟨y, ⟨hy.1,hy.2.le⟩,rfl⟩
  obtain ⟨A,hA⟩ := bd g hg.1 hg.2.continuous
  obtain ⟨B,hB⟩ := bd _ dp (hg.2.continuous_deriv le_rfl)
  exact ⟨max 1 (max A B), lt_of_lt_of_le one_pos (le_max_left ..),
    fun x => (hA x).trans ((le_max_left ..).trans (le_max_right ..)),
    fun x => (hB x).trans ((le_max_right ..).trans (le_max_right ..))⟩

private theorem spaceMax {f g : ℝ → ℝ} {x k q c : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hg : ∀ z, HasDerivAt g q z)
    (hm : IsLocalMax (fun z => exp (k * (f z - c)) - 1 - g z) x) :
    exp (k * (f x - c)) * (k * deriv f x) = q ∧
    k * deriv (deriv f) x + (k * deriv f x)^2 ≤ 0 := by
  have h z := (((hf z).hasDerivAt.sub_const c).const_mul k)
  have he : deriv (fun z => k * (f z - c)) = fun z => k * deriv f z :=
    funext fun z => (h z).deriv
  have hd : HasDerivAt (deriv (fun z => k * (f z - c))) (k * deriv (deriv f) x) x := by
    rw [he]
    exact (hf' x).hasDerivAt.const_mul k
  have hh := contact (fun z => (h z).differentiableAt) hd hg hm
  rwa [he] at hh

private theorem strictSign {k C E p r w q : ℝ}
    (hc : 0 < C) (hk : 2*C < |k|) (he : 0 < E)
    (hq : E * |k| < |q|) (h : E * (k*p) = q)
    (hw : |w| ≤ C * (1+p^2)) (hr : k*r + (k*p)^2 ≤ 0) :
    k * (r+w) < 0 := by
  rw [← h, abs_mul, abs_of_pos he, abs_mul] at hq
  have hkp := lt_of_mul_lt_mul_left hq he.le
  have hp : 1 < |p| := by
    by_contra! hh
    exact hkp.not_ge (mul_le_of_le_one_right (abs_nonneg _) hh)
  have hp2 : 1 < p^2 := by nlinarith [sq_abs p]
  have hw' : |w| < |k| * p^2 := by
    apply hw.trans_lt
    nlinarith [mul_pos hc (sub_pos.mpr hp2), mul_pos (sub_pos.mpr hk) (show 0 < p^2 by linarith)]
  have hkw := mul_lt_mul_of_pos_left hw' (show 0 < |k| by linarith)
  rw [← mul_assoc, ← sq, sq_abs, ← mul_pow, ← abs_mul] at hkw
  linarith [le_abs_self (k*w)]

private theorem noInterior {F : ℝ → ℝ → ℝ} {P b t k C L x y : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : Sol F P 0 b u) (ht : t ∈ Ioo 0 b) (hxy : y < x)
    (hc : 0 < C) (hk : 2*C < |k|)
    (hf : ∀ z, |F (u t z) (deriv (u t) z)| ≤ C * (1+(deriv (u t) z)^2))
    (hl : exp (k * (u t x - u t y)) * |k| < L)
    (hm : ∀ s ∈ Icc 0 t, ∀ a d, d ≤ a →
      exp (k * (u s a - u s d)) - 1 - L*(a-d) ≤
      exp (k * (u t x - u t y)) - 1 - L*(x-y)) : False := by
  have hst := hm t ⟨ht.1.le,le_rfl⟩
  have df := (hu.data t ⟨ht.1.le,ht.2⟩).2.differentiable one_ne_zero
  have ddf := hu.xx t ht
  have hx : IsLocalMax (fun z => exp (k * (u t z - u t y)) - 1 - L*(z-y)) x := by
    filter_upwards [Ioi_mem_nhds hxy] with z hz using hst z y (le_of_lt hz)
  have hy : IsLocalMax (fun z => exp (-k * (u t z - u t x)) - 1 - L*(x-z)) y := by
    filter_upwards [Iio_mem_nhds hxy] with z hz
    change exp (-k * (u t z - u t x)) - 1 - L*(x-z) ≤
      exp (-k * (u t y - u t x)) - 1 - L*(x-y)
    rw [neg_mul, neg_mul, ← mul_neg, ← mul_neg, neg_sub, neg_sub]
    exact hst x z (le_of_lt hz)
  obtain ⟨ax,bx⟩ := spaceMax df ddf
    (q := L) (fun z => by simpa using (((hasDerivAt_id' z).sub_const y).const_mul L)) hx
  obtain ⟨ay,by'⟩ := spaceMax df ddf
    (q := -L) (fun z => by simpa using (((hasDerivAt_id' z).const_sub x).const_mul L)) hy
  have sx := strictSign hc hk (exp_pos _) (hl.trans_le (le_abs_self L)) ax (hf x) bx
  have sy := strictSign hc (show 2*C < |-k| by rwa [abs_neg]) (exp_pos _)
    (show exp (-k * (u t y - u t x)) * |-k| < |-L| by
      rw [abs_neg, abs_neg, neg_mul, ← mul_neg, neg_sub]
      exact hl.trans_le (le_abs_self L)) ay (hf y) by'
  have htime := leftMax ht.1 (((hu.eqn t ht x).sub (hu.eqn t ht y)).const_mul k)
    (fun s hs => exp_le_exp.mp (by
      have h := hm s hs x y hxy.le
      exact (sub_le_sub_iff_right _).mp ((sub_le_sub_iff_right _).mp h)))
  linarith

private theorem initial {f : ℝ → ℝ} {k R L A x y : ℝ}
    (df : Differentiable ℝ f) (hr : ∀ z, |deriv f z| ≤ R)
    (he : exp (k*(f x-f y)) ≤ A) (hl : A * (|k| * R) ≤ L) (hy : y < x) :
    exp (k*(f x-f y)) - 1 - L*(x-y) ≤ 0 := by
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope f hy df.continuous.continuousOn df.differentiableOn
  have hd := (eq_div_iff (sub_pos.mpr hy).ne').mp hz
  have hz' : k * (f x - f y) ≤ |k| * R * (x-y) := by
    rw [← hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hy.le)
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hr z)
  let a := k*(f x-f y)
  change exp a - 1 - L*(x-y) ≤ 0
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have hR := (abs_nonneg _).trans (hr z)
  have h1 := mul_le_mul_of_nonneg_left hz' (exp_pos a).le
  have h2 := mul_le_mul_of_nonneg_right he (show 0 ≤ |k| * R * (x-y) by
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hR) (sub_nonneg.mpr hy.le))
  have h3 := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hy.le)
  dsimp [a] at *
  linarith

private theorem slopeBound {F : ℝ → ℝ → ℝ} {P b T k C L A R : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 0 < P) (hu : Sol F P 0 b u) (ht : T ∈ Ico 0 b)
    (hc : 0 < C) (hk : 2*C < |k|)
    (hf : ∀ t ∈ Ico 0 b, ∀ z,
      |F (u t z) (deriv (u t) z)| ≤ C * (1+(deriv (u t) z)^2))
    (hr : ∀ z, |deriv (u 0) z| ≤ R)
    (ha : 0 < A) (he : ∀ t ∈ Ico 0 b, ∀ x y, exp (k*(u t x-u t y)) ≤ A)
    (hl : A * |k| < L) (hl' : A * (|k| * R) ≤ L) :
    ∀ z, k * deriv (u T) z ≤ L := by
  let W := fun t x y => exp (k*(u t x-u t y)) - 1 - L*(x-y)
  have subT : Icc 0 T ⊆ Ico 0 b := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hw : ∀ x y, y ≤ x → W T x y ≤ 0 := by
    intro a d had
    by_contra! h
    have hcx : ContinuousOn (fun q : ℝ × ℝ × ℝ => u q.1 q.2.1)
        (Icc 0 T ×ˢ (univ ×ˢ univ)) :=
      hu.cont.comp (show Continuous (fun q : ℝ × ℝ × ℝ => (q.1,q.2.1)) by fun_prop).continuousOn
        fun q hq => ⟨subT hq.1,mem_univ _⟩
    have hcy : ContinuousOn (fun q : ℝ × ℝ × ℝ => u q.1 q.2.2)
        (Icc 0 T ×ˢ (univ ×ˢ univ)) :=
      hu.cont.comp (show Continuous (fun q : ℝ × ℝ × ℝ => (q.1,q.2.2)) by fun_prop).continuousOn
        fun q hq => ⟨subT hq.1,mem_univ _⟩
    have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => W q.1 q.2.1 q.2.2)
        (Icc 0 T ×ˢ (univ ×ˢ univ)) := by
      unfold W
      have hec : ContinuousOn (fun q : ℝ × ℝ × ℝ => exp (k*(u q.1 q.2.1-u q.1 q.2.2)))
          (Icc 0 T ×ˢ (univ ×ˢ univ)) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hcx.sub hcy))
      exact (hec.sub continuousOn_const).sub (by fun_prop)
    have per (t) (hs : t ∈ Icc 0 T) (x y : ℝ) : W t (x+P) (y+P) = W t x y := by
      have p := (hu.data t (subT hs)).1
      simp only [W,p x,p y,add_sub_add_right_eq_sub]
    have far (t) (hs : t ∈ Icc 0 T) (x y : ℝ) (hd : A/L ≤ x-y) : W t x y ≤ 0 := by
      unfold W
      linarith [(div_le_iff₀ hL).mp hd, he t (subT hs) x y]
    obtain ⟨t,hs,x,y,hxy,pos,hm⟩ := periodicMax hp ht.1 W hcont per
      ⟨A/L, by positivity,far⟩ ⟨T,⟨ht.1,le_rfl⟩,a,d,had,h⟩
    have hy : y < x := hxy.lt_of_ne (by rintro rfl; simp [W] at pos)
    have st := subT hs
    rcases hs.1.eq_or_lt with h0|h0
    · subst t
      exact pos.not_ge (initial ((hu.data 0 st).2.differentiable one_ne_zero) hr
        (he 0 st x y) hl' hy)
    exact noInterior hu ⟨h0,st.2⟩ hy hc hk (hf t st)
      ((mul_le_mul_of_nonneg_right (he t st x y) (abs_nonneg _)).trans_lt hl)
      (fun s hss => hm s ⟨hss.1,hss.2.trans hs.2⟩)
  intro z
  have df := (hu.data T ht).2.differentiable one_ne_zero
  have hd := (((((df z).hasDerivAt.sub_const (u T z)).const_mul k).exp.sub_const 1).sub
    (((hasDerivAt_id' z).sub_const z).const_mul L))
  have h := rightMax hd (fun s hs => (hw s z hs).trans (by simp))
  simpa [sub_nonpos] using h

private theorem solPatches {F : ℝ → ℝ → ℝ} {P b : ℝ} {u : ℝ → ℝ → ℝ}
    (h : ∀ t ∈ Ico 0 b, ∃ (a c : ℝ) (v : ℝ → ℝ → ℝ), Sol F P a c v ∧
      (0 < t → a < t) ∧ (∀ᶠ s in 𝓝 t, 0 ≤ s → s ∈ Ico a c ∧ u s = v s)) :
    Sol F P 0 b u := by
  constructor
  · intro q hq
    obtain ⟨a,c,v,hv,_,he⟩ := h q.1 hq.1
    have hq' := (he.self_of_nhds hq.1.1).1
    have hh : ∀ᶠ p in 𝓝[Ico 0 b ×ˢ (univ : Set ℝ)] q,
        p.1 ∈ Ico a c ∧ u p.1 = v p.1 := by
      have ht : Tendsto Prod.fst (𝓝[Ico 0 b ×ˢ (univ : Set ℝ)] q) (𝓝 q.1) :=
        continuous_fst.continuousWithinAt
      filter_upwards [ht.eventually he, self_mem_nhdsWithin] with p hp hp'
      exact hp hp'.1.1
    have hs : Ico a c ×ˢ (univ : Set ℝ) ∈ 𝓝[Ico 0 b ×ˢ (univ : Set ℝ)] q :=
      hh.mono fun p hp => ⟨hp.1, mem_univ _⟩
    apply ((hv.cont q ⟨hq', mem_univ _⟩).mono_of_mem_nhdsWithin hs).congr_of_eventuallyEq_of_mem _ hq
    exact hh.mono fun p hp => congrFun hp.2 p.2
  · intro t ht
    obtain ⟨a,c,v,hv,_,he⟩ := h t ht
    obtain ⟨hm,hu⟩ := he.self_of_nhds ht.1
    rw [hu]
    exact hv.data t hm
  · intro t ht
    obtain ⟨a,c,v,hv,ha,he⟩ := h t ⟨ht.1.le, ht.2⟩
    obtain ⟨hm,hu⟩ := he.self_of_nhds ht.1.le
    rw [hu]
    exact hv.xx t ⟨ha ht.1, hm.2⟩
  · intro t ht x
    obtain ⟨a,c,v,hv,ha,he⟩ := h t ⟨ht.1.le, ht.2⟩
    obtain ⟨hm,hu⟩ := he.self_of_nhds ht.1.le
    rw [hu]
    apply (hv.eqn t ⟨ha ht.1, hm.2⟩ x).congr_of_eventuallyEq
    filter_upwards [he, eventually_gt_nhds ht.1] with s hs hs'
    exact congrFun (hs hs'.le).2 x

private theorem restartSol {F : ℝ → ℝ → ℝ} {P b a c : ℝ} {u v : ℝ → ℝ → ℝ}
    (loc : LocalTheory F P) (hu : Sol F P 0 b u) (ha : a ∈ Ico 0 b)
    (hv : Sol F P a c v) (hv0 : v a = u a) :
    ∃ w, Sol F P 0 c w ∧ w 0 = u 0 := by
  have hr : Sol F P a b u := by
    refine ⟨hu.cont.mono ?_, ?_, ?_, ?_⟩
    · exact fun q hq => ⟨⟨ha.1.trans hq.1.1, hq.1.2⟩, hq.2⟩
    · exact fun t ht => hu.data t ⟨ha.1.trans ht.1,ht.2⟩
    · exact fun t ht => hu.xx t ⟨ha.1.trans_lt ht.1,ht.2⟩
    · exact fun t ht => hu.eqn t ⟨ha.1.trans_lt ht.1,ht.2⟩
  let w : ℝ → ℝ → ℝ := fun t => if t < b then u t else v t
  refine ⟨w, solPatches ?_, if_pos (ha.1.trans_lt ha.2)⟩
  intro t ht
  by_cases hb : t < b
  · refine ⟨0,b,u,hu,id,?_⟩
    filter_upwards [eventually_lt_nhds hb] with s hs
    exact fun h0 => ⟨⟨h0,hs⟩, if_pos hs⟩
  · have hat : a < t := ha.2.trans_le (le_of_not_gt hb)
    refine ⟨a,c,v,hv,fun _ => hat,?_⟩
    filter_upwards [eventually_gt_nhds hat, eventually_lt_nhds ht.2] with s hs hsc
    intro _
    refine ⟨⟨hs.le,hsc⟩,?_⟩
    by_cases hsb : s < b
    · exact (if_pos hsb : w s = u s).trans
        (loc.uniq hr hv hv0.symm s ⟨hs.le, lt_min hsb hsc⟩)
    · exact if_neg hsb

private theorem globalSol (F : ℝ → ℝ → ℝ) (P : ℝ) (g : ℝ → ℝ) (hp : 0 < P)
    (loc : LocalTheory F P) (hg : Data P g) (ap : Apriori F P g)
    (grad : ∀ M : ℝ, 0 < M → ∃ B : ℝ, ∀ (b : ℝ) (u : ℝ → ℝ → ℝ),
      Sol F P 0 b u → u 0 = g → (∀ t ∈ Ico 0 b, ∀ x, |u t x| ≤ M) →
      ∀ t ∈ Ico 0 b, ∀ x, |deriv (u t) x| ≤ B) :
    ∃ u : ℝ → ℝ → ℝ, u 0 = g ∧ ∀ b : ℝ, 0 < b → Sol F P 0 b u := by
  obtain ⟨R,hR,hgR,hg'R⟩ := dataBound hp hg
  obtain ⟨e,he,seed⟩ := loc.existence R hR
  obtain ⟨v,hv,hv0⟩ := seed 0 g hg hgR hg'R
  have reach : ∀ t : ℝ, ∃ (b : ℝ) (u : ℝ → ℝ → ℝ), t < b ∧ Sol F P 0 b u ∧ u 0 = g := by
    intro t
    let T := max t 1
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨M,hM,hm⟩ := ap T hT
    obtain ⟨B,hB⟩ := grad M hM
    obtain ⟨d,hd,run⟩ := loc.existence (max M B) (hM.trans_le (le_max_left _ _))
    have steps : ∀ n : ℕ, ∃ (b : ℝ) (u : ℝ → ℝ → ℝ),
        (T < b ∨ (n : ℝ) * (d / 2) < b) ∧ Sol F P 0 b u ∧ u 0 = g := by
      intro n
      induction n with
      | zero => exact ⟨0+e,v,Or.inr (by simpa using he),hv,hv0⟩
      | succ n ih =>
        obtain ⟨b,u,hb,hu,hu0⟩ := ih
        by_cases h : T < b
        · exact ⟨b,u,Or.inl h,hu,hu0⟩
        have bound : ∀ s ∈ Ico 0 b, ∀ x, |u s x| ≤ M :=
          fun s hs => hm b u hu hu0 s hs (hs.2.le.trans (le_of_not_gt h))
        let a := (n : ℝ) * (d / 2)
        have ha : a ∈ Ico 0 b := ⟨by unfold a; positivity, hb.resolve_left h⟩
        obtain ⟨w,hw,hw0⟩ := run a (u a) (hu.data a ha)
          (fun x => (bound a ha x).trans (le_max_left _ _))
          (fun x => (hB b u hu hu0 bound a ha x).trans (le_max_right _ _))
        obtain ⟨z,hz,hz0⟩ := restartSol loc hu ha hw hw0
        refine ⟨a+d,z,Or.inr ?_,hz,hz0.trans hu0⟩
        unfold a
        rw [Nat.cast_succ]
        linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (T / (d / 2))
    obtain ⟨b,u,hb,hu,hu0⟩ := steps n
    have hnb := (div_lt_iff₀ (half_pos hd)).mp hn
    exact ⟨b,u,(le_max_left t 1).trans_lt (hb.elim id (fun h => hnb.trans h)),hu,hu0⟩
  choose c v' hc using reach
  refine ⟨fun t => v' t t, (hc 0).2.2, ?_⟩
  intro b _
  apply solPatches
  intro t ht
  refine ⟨0,c t,v' t,(hc t).2.1,id,?_⟩
  filter_upwards [eventually_lt_nhds (hc t).1] with s hs
  intro h0
  exact ⟨⟨h0,hs⟩,loc.uniq (hc s).2.1 (hc t).2.1 ((hc s).2.2.trans (hc t).2.2.symm)
    s ⟨h0, lt_min (hc s).1 hs⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_133983.main := by
  constructor
  · intro lam M hM
    refine ⟨|lam| * M + M + 1, by positivity, ?_⟩
    intro z p hz
    have hp : |p| ≤ 1 + p^2 := by nlinarith [sq_abs p, sq_nonneg (|p|-1)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hz (abs_nonneg lam)
    have h2 := mul_le_mul hz hp (abs_nonneg p) hM
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg lam) hM) (sq_nonneg p)]
  intro F P g hp hq loc hg ap
  apply globalSol F P g hp loc hg ap
  intro M hm
  obtain ⟨C,hc,hF⟩ := hq M hm.le
  obtain ⟨R,hr,_,hR⟩ := dataBound hp hg
  let K := 2*C+1
  let A := exp (K*(M+M))
  let L := A*K + A*(K*R) + 1
  have hK : 0 < K := by unfold K; positivity
  have hA : 0 < A := exp_pos _
  have hl : A*K < L := by unfold L; linarith [mul_pos hA (mul_pos hK hr)]
  have hl' : A*(K*R) ≤ L := by unfold L; linarith [mul_pos hA hK]
  refine ⟨L/K, ?_⟩
  intro b u hu hu0 hb t ht z
  have hs (k : ℝ) (hk : |k| = K) : k * deriv (u t) z ≤ L := by
    have hE (s) (h : s ∈ Ico 0 b) (x y : ℝ) : exp (k*(u s x-u s y)) ≤ A := by
      apply exp_le_exp.mpr
      apply (le_abs_self _).trans
      rw [abs_mul,hk]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (hb s h x) (hb s h y))) hK.le
    exact slopeBound hp hu ht hc (by rw [hk]; unfold K; linarith)
      (fun s h x => hF _ _ (hb s h x)) (by rw [hu0]; exact hR) hA hE
      (by rwa [hk]) (by rwa [hk]) z
  have h1 := hs K (abs_of_pos hK)
  have h2 := hs (-K) (by rw [abs_neg, abs_of_pos hK])
  apply (le_div_iff₀ hK).mpr
  rw [mul_comm, ← abs_of_pos hK, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, h1⟩
