import OMAStatements.S_mo_511926

/-!
# A dense simple line in the plane is nowhere locally connected

We use one recurrent open disk away from the point in question. Later
excursions out of this disk separate earlier visits. A diagonal argument
over rational times then separates the entire portion of the curve outside
the disk. The separation uses continuous lifts of complex logarithms.
-/

noncomputable section
namespace PlaneLine
open Set Filter Topology Metric

/-- A continuous logarithmic increment along a path, for a moving observer. -/
structure Inc (g : unitInterval → ℂ) (s : Set ℂ) (u : ℂ → ℂ) : Prop where
  cont : ContinuousOn u s
  track : ∀ z ∈ s, ∃ l : unitInterval → ℂ, Continuous l ∧ l 0 = 0 ∧ l 1 = u z ∧
    ∀ t, Complex.exp (l t) = (g t - z) / (g 0 - z)

lemma increments {g : unitInterval → ℂ} (hg : Continuous g) {s : Set ℂ}
    (hne : ∀ z ∈ s, ∀ t, g t ≠ z) : ∃ u, Inc g s u := by
  classical
  let H : C(unitInterval × s, {z : ℂ // z ≠ 0}) := {
    toFun := fun p => ⟨(g p.1 - p.2.val) / (g 0 - p.2.val),
      div_ne_zero (sub_ne_zero.mpr (hne _ p.2.property _))
        (sub_ne_zero.mpr (hne _ p.2.property _))⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro p
        exact sub_ne_zero.mpr (hne _ p.2.property _) }
  let c : C(s, ℂ) := .const _ 0
  have h0 : ∀ z : s, H (0,z) =
      (⟨Complex.exp (c z), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro z
    apply Subtype.ext
    change (g 0 - z.val) / (g 0 - z.val) = Complex.exp 0
    rw [div_self (sub_ne_zero.mpr (hne _ z.property _)), Complex.exp_zero]
  let E := Complex.isCoveringMap_exp.liftHomotopy H c h0
  let u (z : ℂ) := if hz : z ∈ s then E (1,⟨z,hz⟩) else 0
  have hu (z : s) : u z.val = E (1,z) := by simp [u, z.property]
  refine ⟨u, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show Continuous (fun z : s => E (1,z)) by fun_prop).congr (fun z => (hu z).symm)
  intro z hz
  let w : s := ⟨z,hz⟩
  refine ⟨fun t => E (t,w), by fun_prop,
    Complex.isCoveringMap_exp.liftHomotopy_zero H c h0 w, (hu w).symm, ?_⟩
  intro t
  exact congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H c h0) (t,w))

lemma Inc.exp {g : unitInterval → ℂ} {s : Set ℂ} {u : ℂ → ℂ} (hu : Inc g s u)
    {z : ℂ} (hz : z ∈ s) : Complex.exp (u z) = (g 1 - z) / (g 0 - z) := by
  obtain ⟨l, _, _, hl, he⟩ := hu.track z hz
  rw [← hl, he]

lemma constant_exp {g : unitInterval → ℂ} (hg : Continuous g)
    (h : ∀ t, Complex.exp (g t) = Complex.exp (g 0)) : g 1 = g 0 := by
  have he : g = fun _ => g 0 := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hg continuous_const _ 0 rfl
    ext t
    exact h t
  exact congrFun he 1

lemma local_exp {X : Type} [TopologicalSpace X] {s : Set X} {g : X → ℂ}
    (hc : ContinuousOn g s) (he : ∀ x ∈ s, ∀ y ∈ s, Complex.exp (g x) = Complex.exp (g y))
    {x : X} (hx : x ∈ s) : ∀ᶠ y in 𝓝[s] x, g y = g x := by
  obtain ⟨U, ho, hu, hi⟩ :=
    Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (g x)
  filter_upwards [(hc x hx).preimage_mem_nhdsWithin (ho.mem_nhds hu), self_mem_nhdsWithin]
    with y hy hys
  exact hi hy hu (Subtype.ext (he y hys x hx))

lemma no_log {o c : ℂ} {r : ℝ} (hc : c ∈ ball o r) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball o r \ {c}))
    (he : ∀ z ∈ ball o r \ {c}, Complex.exp (f z) = c-z) : False := by
  obtain ⟨ε, hp, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hc)
  obtain ⟨d, hd, hd'⟩ := exists_between hp
  let t (s : unitInterval) := ((s.val * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  let z (s : unitInterval) := c - d * Complex.exp (t s)
  have hz (s : unitInterval) : z s ∈ ball o r \ {c} := by
    have hm : dist (z s) c = d := by
      rw [Complex.dist_eq, show z s - c = -(d * Complex.exp (t s)) by unfold z; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨hsub (mem_ball.mpr (hm.trans_lt hd')), (dist_pos.mp (hm.symm ▸ hd : 0 < dist (z s) c))⟩
  have hcont : Continuous z := by unfold z t; fun_prop
  have hval (s : unitInterval) : Complex.exp (f (z s) - t s) = d := by
    rw [Complex.exp_sub, he _ (hz s), show c - z s = d * Complex.exp (t s) by unfold z; ring]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  have hs := constant_exp ((hf.comp_continuous hcont hz).sub
    (show Continuous t by unfold t; fun_prop)) (fun s => (hval s).trans (hval 0).symm)
  have h0 : t 0 = 0 := by simp [t]
  have h1 : t 1 = 2 * Real.pi * Complex.I := by simp [t]
  have hzz : z 1 = z 0 := by simp [z, h0, h1, Complex.exp_two_pi_mul_I]
  change f (z 1) - t 1 = f (z 0) - t 0 at hs
  rw [hzz, h0, sub_zero, sub_eq_self, h1] at hs
  exact Complex.two_pi_I_ne_zero hs

/-- A single branch on the whole disk, normalized at its center. -/
def chord (o p z : ℂ) := Complex.log ((p-z)/(p-o))

lemma ratio_slit {p z o : ℂ} (h : dist z o < dist p o) :
    (p-z)/(p-o) ∈ Complex.slitPlane := by
  have hpo := sub_ne_zero.mpr (dist_pos.mp (lt_of_le_of_lt dist_nonneg h))
  have he : ‖1 - (p-z)/(p-o)‖ < 1 := by
    rw [show 1 - (p-z)/(p-o) = (z-o)/(p-o) by field_simp; ring, norm_div]
    rw [← Complex.dist_eq, ← Complex.dist_eq, div_lt_one (by exact lt_of_le_of_lt dist_nonneg h)]
    exact h
  apply Complex.mem_slitPlane_iff.mpr
  left
  have := lt_of_le_of_lt (Complex.abs_re_le_norm _) he
  rw [Complex.sub_re, Complex.one_re] at this
  linarith [(abs_lt.mp this).2]

lemma exp_chord {p z o : ℂ} (h : dist z o < dist p o) :
    Complex.exp (chord o p z) = (p-z)/(p-o) := by
  apply Complex.exp_log
  exact div_ne_zero (sub_ne_zero.mpr (by rintro rfl; exact h.false))
    (sub_ne_zero.mpr (dist_pos.mp (lt_of_le_of_lt dist_nonneg h)))

lemma chord_cont {p o : ℂ} {r : ℝ} (hp : p ∉ closedBall o r) :
    ContinuousOn (chord o p) (closedBall o r) := by
  unfold chord
  exact ContinuousOn.clog (by fun_prop) (fun _ hz =>
    ratio_slit ((mem_closedBall.mp hz).trans_lt (lt_of_not_ge (mt mem_closedBall.mpr hp))))

lemma chord_out {z o : ℂ} {r : ℝ} (hz : z ∈ closedBall o r) :
    ContinuousOn (fun p => chord o p z) (closedBall o r)ᶜ := by
  have h (p : ℂ) (hp : p ∈ (closedBall o r)ᶜ) : dist z o < dist p o :=
    (mem_closedBall.mp hz).trans_lt (lt_of_not_ge (mt mem_closedBall.mpr hp))
  unfold chord
  apply ContinuousOn.clog
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun p hp => sub_ne_zero.mpr (dist_pos.mp (lt_of_le_of_lt dist_nonneg (h p hp)))
  exact fun p hp => ratio_slit (h p hp)

/-- Two logarithms glued around a puncture cannot differ by a single constant. -/
lemma seam {o c : ℂ} {r : ℝ} (hc : c ∈ ball o r) {U V : Set ℂ}
    (ho : IsOpen U) (ho' : IsOpen V) (hcvr : ball o r \ {c} ⊆ U ∪ V)
    {F G : ℂ → ℂ} (hf : ContinuousOn F U) (hg : ContinuousOn G V)
    (he : ∀ z ∈ U, Complex.exp (F z) = c-z)
    (he' : ∀ z ∈ V, Complex.exp (G z) = c-z) :
    ∃ z ∈ U ∩ V, ∃ w ∈ U ∩ V, F z - G z ≠ F w - G w := by
  classical
  by_contra! hn
  obtain ⟨k, hk, hs⟩ : ∃ k : ℂ, Complex.exp k = 1 ∧ ∀ z ∈ U ∩ V, F z = G z + k := by
    by_cases ht : (U ∩ V).Nonempty
    · obtain ⟨w, hw⟩ := ht
      refine ⟨F w - G w, ?_, fun z hz => ?_⟩
      · rw [Complex.exp_sub, he w hw.1, ← he' w hw.2, div_self (Complex.exp_ne_zero _)]
      · linear_combination hn z hz w hw
    · exact ⟨0, Complex.exp_zero, fun z hz => (ht ⟨z,hz⟩).elim⟩
  let f (z : ℂ) := if z ∈ U then F z else G z + k
  have hfu : EqOn f F U := fun z hz => if_pos hz
  have hfv : EqOn f (fun z => G z + k) V := by
    intro z hz
    by_cases hu : z ∈ U
    · exact (hfu hu).trans (hs z ⟨hu,hz⟩)
    · exact if_neg hu
  have cf := (hf.congr hfu).union_of_isOpen
    ((hg.add continuousOn_const).congr hfv) ho ho'
  apply no_log hc f (cf.mono hcvr)
  intro z hz
  rcases hcvr hz with hu | hv
  · rw [hfu hu, he z hu]
  · rw [hfv hv, Complex.exp_add, he' z hv, hk, mul_one]

def based (o p : ℂ) (u : ℂ → ℂ) (z : ℂ) :=
  u z + chord o p z + Complex.log (p-o)

lemma based_exp {o : ℂ} {r : ℝ} {g : unitInterval → ℂ} {u : ℂ → ℂ}
    (hp : g 0 ∉ closedBall o r) (hu : Inc g (range g)ᶜ u)
    {z : ℂ} (hz : z ∈ closedBall o r \ range g) :
    Complex.exp (based o (g 0) u z) = g 1 - z := by
  have hl := (mem_closedBall.mp hz.1).trans_lt (lt_of_not_ge (mt mem_closedBall.mpr hp))
  have h0 := sub_ne_zero.mpr (dist_pos.mp (lt_of_le_of_lt dist_nonneg hl))
  have h1 : g 0 - z ≠ 0 := sub_ne_zero.mpr (fun he => hz.2 ⟨_,he⟩)
  rw [based, Complex.exp_add, Complex.exp_add, hu.exp hz.2,
    exp_chord hl, Complex.exp_log h0]
  field_simp

lemma based_cont {o : ℂ} {r : ℝ} {g : unitInterval → ℂ} {u : ℂ → ℂ}
    (hp : g 0 ∉ closedBall o r) (hu : Inc g (range g)ᶜ u) :
    ContinuousOn (based o (g 0) u) (closedBall o r \ range g) := by
  exact ((hu.cont.mono fun _ h => h.2).add
    ((chord_cont hp).mono fun _ h => h.1)).add continuousOn_const

/-- Reciprocity of logarithmic increments for two disjoint paths. -/
lemma reciprocity {g h : unitInterval → ℂ} (hh : Continuous h)
    {u v : ℂ → ℂ} (hu : Inc g (range g)ᶜ u) (hv : Inc h (range h)ᶜ v)
    (hd : ∀ s t, g s ≠ h t) :
    u (h 1) - u (h 0) = v (g 1) - v (g 0) := by
  have hnot (s) : g s ∈ (range h)ᶜ := by
    rintro ⟨t,ht⟩
    exact hd s t ht.symm
  obtain ⟨l, cl, l0, l1, el⟩ := hv.track _ (hnot 0)
  obtain ⟨m, cm, m0, m1, em⟩ := hv.track _ (hnot 1)
  have ht (t) : h t ∈ (range g)ᶜ := by
    rintro ⟨s,hs⟩
    exact hd s t hs
  let w (t : unitInterval) := u (h t) - m t + l t
  have cw : Continuous w := ((hu.cont.comp_continuous hh ht).sub cm).add cl
  have wexp (t) : Complex.exp (w t) = Complex.exp (w 0) := by
    simp only [w, m0, l0, sub_zero, add_zero, Complex.exp_add, Complex.exp_sub,
      hu.exp (ht t), hu.exp (ht 0), el, em]
    have hsg (i j) := sub_ne_zero.mpr (hd i j)
    have hgs (i j) := sub_ne_zero.mpr (hd j i).symm
    field_simp [hsg, hgs]
    ring
  have he := constant_exp cw wexp
  simp only [w, l0, m0, l1, m1] at he
  linear_combination he

/-! ## Visits to the disk and the two distinct labels -/

/-- A point visited arbitrarily closely, arbitrarily late. -/
def Returns (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∀ U ∈ 𝓝 z, ∀ T : ℝ, ∃ t > T, f t ∈ U

lemma closed_class {s : Set ℝ} (hs : IsClosed s) {l : ℝ → ℂ}
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, l y = l x) (p : ℂ → Prop) :
    IsClosed {x | x ∈ s ∧ p (l x)} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have hxs := isClosed_iff_frequently.mp hs x (hx.mono fun _ h => h.1)
  have he := eventually_nhdsWithin_iff.mp (hl x hxs)
  obtain ⟨y, ⟨hy, hp⟩, hy'⟩ := (hx.and_eventually he).exists
  exact ⟨hxs, hy' hy ▸ hp⟩

lemma open_class {s : Set ℂ} (hs : IsOpen s) {l : ℂ → ℂ}
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, l y = l x) (p : ℂ → Prop) :
    IsOpen {x | x ∈ s ∧ p (l x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hp⟩
  have he := eventually_nhdsWithin_iff.mp (hl x hx)
  filter_upwards [he, hs.mem_nhds hx] with y hy h
  exact ⟨h, (hy h).symm ▸ hp⟩

/-- A label change on compact visit times occurs across an actual gap. -/
lemma jump {s : Set ℝ} (hs : IsCompact s) {l : ℝ → ℂ}
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, l y = l x)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : ∀ x ∈ s, a ≤ x) (hd : l a ≠ l b) :
    ∃ u ∈ s, ∃ v ∈ s, u < v ∧ l u ≠ l v ∧ ∀ t ∈ Ioo u v, t ∉ s := by
  have h2 : IsCompact {x | x ∈ s ∧ l a ≠ l x} :=
    hs.of_isClosed_subset (closed_class hs.isClosed hl (l a ≠ ·)) (fun _ h => h.1)
  obtain ⟨v, ⟨hv, hv'⟩, hmin⟩ := h2.exists_isLeast ⟨b, hb, hd⟩
  have h3 : IsCompact {x | x ∈ s ∧ l a = l x} :=
    hs.of_isClosed_subset (closed_class hs.isClosed hl (l a = ·)) (fun _ h => h.1)
  obtain ⟨u, ⟨⟨hu, hu'⟩, huv⟩, hmax⟩ :=
    (h3.inter_right (isClosed_Iic (a := v))).exists_isGreatest
      ⟨a, ⟨ha, rfl⟩, hab v hv⟩
  have hne : l u ≠ l v := fun he => hv' (hu'.trans he)
  refine ⟨u, hu, v, hv, lt_of_le_of_ne huv (ne_of_apply_ne l hne), hne, ?_⟩
  intro t ht hts
  by_cases he : l a = l t
  · exact ht.1.not_ge (hmax ⟨⟨hts, he⟩, ht.2.le⟩)
  exact ht.2.not_ge (hmin ⟨hts, he⟩)

/-- Repeated visits to the two labels force arbitrarily late excursions. -/
lemma later {f : ℝ → ℂ} (hf : Continuous f) {o : ℂ} {r : ℝ}
    (hr : ∀ z ∈ ball o r, Returns f z)
    {O : Set ℂ} (ho : IsOpen O) {l : ℂ → ℂ}
    (hl : ContinuousOn l (closedBall o r ∩ O))
    (he : ∀ z ∈ closedBall o r ∩ O, Complex.exp (l z) = 1)
    {T : ℝ} (ht : ∀ t > T, f t ∈ O)
    (hd : ∃ z ∈ ball o r ∩ O, ∃ w ∈ ball o r ∩ O, l z ≠ l w) :
    ∃ u v, T < u ∧ u < v ∧ f u ∈ closedBall o r ∧ f v ∈ closedBall o r ∧
      l (f u) ≠ l (f v) ∧ ∀ t ∈ Ioo u v, f t ∉ closedBall o r := by
  have hk (z) (hz : z ∈ ball o r ∩ O) (R : ℝ) :
      ∃ t > R, f t ∈ closedBall o r ∧ l (f t) = l z := by
    have hc := local_exp hl (fun x hx y hy => (he x hx).trans (he y hy).symm)
      (x := z) ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hb : closedBall o r ∩ O ∈ 𝓝 z :=
      inter_mem (mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall)
        (ho.mem_nhds hz.2)
    rw [nhdsWithin_eq_nhds.mpr hb] at hc
    obtain ⟨t, ht', ht'', h⟩ := hr z hz.1 _ (inter_mem hb hc) R
    exact ⟨t, ht', ht''.1, h⟩
  obtain ⟨z, hz, w, hw, hn⟩ := hd
  obtain ⟨a, ha, ha', ha''⟩ := hk z hz T
  obtain ⟨b, hb, hb', hb''⟩ := hk w hw a
  let s := Icc a b ∩ f ⁻¹' closedBall o r
  have hs : IsCompact s := isCompact_Icc.inter_right (isClosed_closedBall.preimage hf)
  have hm : MapsTo f s (closedBall o r ∩ O) := fun x hx =>
    ⟨hx.2, ht x (ha.trans_le hx.1.1)⟩
  have hc := hl.comp hf.continuousOn hm
  have hlocal (x) (hx : x ∈ s) := local_exp hc
    (fun i hi j hj => (he _ (hm hi)).trans (he _ (hm hj)).symm) hx
  have hn' : l (f a) ≠ l (f b) := by rwa [ha'', hb'']
  obtain ⟨u, hu, v, hv, huv, hd', he'⟩ := jump hs hlocal ⟨left_mem_Icc.mpr hb.le, ha'⟩
    ⟨right_mem_Icc.mpr hb.le, hb'⟩ (fun _ h => h.1.1) hn'
  refine ⟨u, v, ha.trans_le hu.1.1, huv, hu.2, hv.2, hd', ?_⟩
  exact fun t h h' => he' t h ⟨⟨hu.1.1.trans h.1.le, h.2.le.trans hv.1.2⟩, h'⟩

def piece (f : ℝ → ℂ) (a b : ℝ) := f ∘ (Path.segment a b)

lemma piece_cont {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    Continuous (piece f a b) := hf.comp (Path.segment a b).continuous

@[simp] lemma piece_zero (f : ℝ → ℂ) (a b : ℝ) : piece f a b 0 = f a := by simp [piece]
@[simp] lemma piece_one (f : ℝ → ℂ) (a b : ℝ) : piece f a b 1 = f b := by simp [piece]

lemma piece_range (f : ℝ → ℂ) (a b : ℝ) :
    range (piece f a b) = f '' uIcc a b := by
  rw [piece, range_comp, Path.range_segment, segment_eq_uIcc]

lemma inc_exists {g : unitInterval → ℂ} (hg : Continuous g) :
    ∃ u, Inc g (range g)ᶜ u :=
  increments hg (fun _ hz t he => hz ⟨t, he⟩)

def label (o : ℂ) (g h : unitInterval → ℂ) (i j : ℂ → ℂ) (z : ℂ) :=
  based o (g 0) i z - based o (h 0) j z

/-- Two incoming arcs meeting at a single point inside the disk force a jump. -/
lemma crossing {f : ℝ → ℂ} (hf : Continuous f) {o : ℂ} {r : ℝ}
    (hr : ∀ z ∈ ball o r, Returns f z) {g h : unitInterval → ℂ}
    (cg : Continuous g) (ch : Continuous h) {i j : ℂ → ℂ}
    (hi : Inc g (range g)ᶜ i) (hj : Inc h (range h)ᶜ j)
    (pg : g 0 ∉ closedBall o r) (ph : h 0 ∉ closedBall o r)
    (h1 : g 1 = h 1) (hc : g 1 ∈ ball o r)
    (hm : ∀ z ∈ range g, z ∈ range h → z = g 1)
    {T : ℝ} (ht : ∀ t > T, f t ∉ range g ∧ f t ∉ range h) :
    ∃ u v, T < u ∧ u < v ∧ f u ∈ closedBall o r ∧ f v ∈ closedBall o r ∧
      label o g h i j (f u) ≠ label o g h i j (f v) ∧
      ∀ t ∈ Ioo u v, f t ∉ closedBall o r := by
  have go := (isCompact_range cg).isClosed.isOpen_compl
  have ho := (isCompact_range ch).isClosed.isOpen_compl
  have gi := based_cont pg hi
  have hj' := based_cont ph hj
  refine later hf hr (go.inter ho) (l := label o g h i j) ?cont ?exp ht ?diff
  case diff =>
    have hcvr : ball o r \ {g 1} ⊆ (ball o r \ range g) ∪ (ball o r \ range h) := by
      rintro z ⟨hz, hn⟩
      by_cases hg : z ∈ range g
      · exact .inr ⟨hz, fun hh => hn (hm z hg hh)⟩
      exact .inl ⟨hz, hg⟩
    obtain ⟨z, hz, w, hw, hd⟩ := seam hc (isOpen_ball.inter go) (isOpen_ball.inter ho)
      hcvr (gi.mono fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩)
      (hj'.mono fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩)
      (fun _ hz => based_exp pg hi ⟨ball_subset_closedBall hz.1, hz.2⟩)
      (fun _ hz => (based_exp ph hj ⟨ball_subset_closedBall hz.1, hz.2⟩).trans
        (congrArg (· - _) h1.symm))
    exact ⟨z, ⟨hz.1.1,hz.1.2,hz.2.2⟩, w, ⟨hw.1.1,hw.1.2,hw.2.2⟩, hd⟩
  case cont => exact (gi.mono fun _ hz => ⟨hz.1,hz.2.1⟩).sub (hj'.mono fun _ hz => ⟨hz.1,hz.2.2⟩)
  case exp =>
    rintro z ⟨hz, hg, hh⟩
    rw [label, Complex.exp_sub, based_exp pg hi ⟨hz, hg⟩, h1,
      ← based_exp ph hj ⟨hz, hh⟩, div_self (Complex.exp_ne_zero _)]

/-! ## The separation lemma -/

/-- Open sides of a partition of D by S. -/
structure Split (D S L R : Set ℂ) : Prop where
  ol : IsOpen L
  oright : IsOpen R
  left : L ⊆ D \ S
  right : R ⊆ D \ S
  dis : Disjoint L R
  cover : D \ S ⊆ L ∪ R

lemma Split.swap {D S L R : Set ℂ} (h : Split D S L R) : Split D S R L :=
  ⟨h.oright, h.ol, h.right, h.left, h.dis.symm, union_comm L R ▸ h.cover⟩

def winding (o : ℂ) (k : unitInterval → ℂ) (v : ℂ → ℂ) (p : ℂ) :=
  v p + chord o p (k 0) - chord o p (k 1)

lemma winding_exp {o : ℂ} {r : ℝ} {k : unitInterval → ℂ} {v : ℂ → ℂ}
    (hv : Inc k (range k)ᶜ v) (h0 : k 0 ∈ closedBall o r) (h1 : k 1 ∈ closedBall o r)
    {p : ℂ} (hp : p ∈ (closedBall o r)ᶜ \ range k) :
    Complex.exp (winding o k v p) = 1 := by
  have ht : r < dist p o := lt_of_not_ge (mt mem_closedBall.mpr hp.1)
  have ho : p - o ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (lt_of_le_of_lt
    (le_trans dist_nonneg (mem_closedBall.mp h0)) ht))
  have hn (t) : k t - p ≠ 0 := sub_ne_zero.mpr (fun he => hp.2 ⟨t,he⟩)
  have hn' (t) : p - k t ≠ 0 := sub_ne_zero.mpr (fun he => hp.2 ⟨t,he.symm⟩)
  rw [winding, Complex.exp_sub, Complex.exp_add, hv.exp hp.2,
      exp_chord ((mem_closedBall.mp h0).trans_lt ht),
      exp_chord ((mem_closedBall.mp h1).trans_lt ht)]
  field_simp [hn, hn']
  ring

lemma wind_split {o : ℂ} {r : ℝ} {k : unitInterval → ℂ} {v : ℂ → ℂ}
    (ck : Continuous k) (hv : Inc k (range k)ᶜ v)
    (h0 : k 0 ∈ closedBall o r) (h1 : k 1 ∈ closedBall o r)
    {p q : ℂ} (hp : p ∈ (closedBall o r)ᶜ \ range k)
    (hq : q ∈ (closedBall o r)ᶜ \ range k)
    (hne : winding o k v p ≠ winding o k v q) :
    ∃ L R, Split (closedBall o r)ᶜ (range k) L R ∧ p ∈ L ∧ q ∈ R := by
  let s := (closedBall o r)ᶜ \ range k
  have hs : IsOpen s := isClosed_closedBall.isOpen_compl.sdiff (isCompact_range ck).isClosed
  have hc : ContinuousOn (winding o k v) s :=
    ((hv.cont.mono fun _ h => h.2).add ((chord_out h0).mono fun _ h => h.1)).sub
      ((chord_out h1).mono fun _ h => h.1)
  have he (x) (hx : x ∈ s) := local_exp hc (fun _ a _ b =>
    (winding_exp hv h0 h1 a).trans (winding_exp hv h0 h1 b).symm) hx
  let w := winding o k v
  refine ⟨{x | x ∈ s ∧ w p = w x}, {x | x ∈ s ∧ w p ≠ w x},
    ⟨open_class hs he (w p = ·), open_class hs he (w p ≠ ·),
    fun _ h => h.1, fun _ h => h.1,
    disjoint_left.mpr (fun _ h h' => h'.2 h.2), ?_⟩, ⟨hp,rfl⟩, hq,hne⟩
  intro x hx
  by_cases h : w p = w x
  · exact .inl ⟨hx,h⟩
  exact .inr ⟨hx,h⟩

/-- The change in the old label is detected by the winding of the new arc. -/
lemma wind_change {o : ℂ} {k g h : unitInterval → ℂ} {v i j : ℂ → ℂ}
    (ck : Continuous k) (hv : Inc k (range k)ᶜ v)
    (hi : Inc g (range g)ᶜ i) (hj : Inc h (range h)ᶜ j)
    (h1 : g 1 = h 1) (hgk : ∀ s t, g s ≠ k t) (hhk : ∀ s t, h s ≠ k t)
    (hn : label o g h i j (k 0) ≠ label o g h i j (k 1)) :
    winding o k v (g 0) ≠ winding o k v (h 0) := by
  have hi' := reciprocity ck hi hv hgk
  have hj' := reciprocity ck hj hv hhk
  rw [h1] at hi'
  intro he
  apply hn
  unfold label based
  unfold winding at he
  linear_combination hj' - hi' + he

lemma Split.trim {D S L R S' : Set ℂ} (h : Split D S L R) (he : D \ S = D \ S') :
    Split D S' L R :=
  ⟨h.ol, h.oright, he ▸ h.left, he ▸ h.right, h.dis, he ▸ h.cover⟩

lemma trim_piece {D : Set ℂ} {f : ℝ → ℂ} {u v : ℝ} (huv : u < v)
    (hu : f u ∉ D) (hv : f v ∉ D) :
    D \ range (piece f u v) = D \ f '' Ioo u v := by
  rw [piece_range, uIcc_of_le huv.le]
  refine Subset.antisymm (fun _ h => ⟨h.1, fun hh => h.2 (image_mono Ioo_subset_Icc_self hh)⟩) ?_
  rintro z ⟨hz,hz'⟩
  refine ⟨hz, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact hz' ⟨t, ⟨ht.1.lt_of_ne (fun e => hu (e.symm ▸ hz)),
    ht.2.lt_of_ne (fun e => hv (e ▸ hz))⟩, rfl⟩

/-- A later excursion separates two times on either side of an interior visit. -/
theorem excursion {f : ℝ → ℂ} (hf : Continuous f) (hin : Function.Injective f)
    {o : ℂ} {r : ℝ} (hr : ∀ z ∈ ball o r, Returns f z)
    {a b c T : ℝ} (ha : f a ∉ closedBall o r) (hb : f b ∉ closedBall o r)
    (hc : f c ∈ ball o r) (hacb : (a < c ∧ c < b) ∨ (b < c ∧ c < a))
    (hta : a ≤ T) (htb : b ≤ T) :
    ∃ u v L R, T < u ∧ u < v ∧ (∀ t ∈ Ioo u v, f t ∉ closedBall o r) ∧
      Split (closedBall o r)ᶜ (f '' Ioo u v) L R ∧ f a ∈ L ∧ f b ∈ R := by
  let g := piece f a c
  let h := piece f b c
  have cg := piece_cont hf a c
  have ch := piece_cont hf b c
  obtain ⟨i, hi⟩ := inc_exists cg
  obtain ⟨j, hj⟩ := inc_exists ch
  have h1 : g 1 = h 1 := by simp [g,h]
  have hm : ∀ z ∈ range g, z ∈ range h → z = g 1 := by
    simp only [g, h, piece_range, piece_one]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl := hin hyx
    apply congrArg f
    rw [mem_uIcc] at hx hy
    rcases hacb with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hx with ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases hy with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
  have hct : c ≤ T := hacb.elim (fun p => p.2.le.trans htb) (fun p => p.2.le.trans hta)
  have hout (t : ℝ) (ht : T < t) (x : ℝ) (hx : x ≤ T) :
      f t ∉ range (piece f x c) := by
    rw [piece_range]
    rintro ⟨y, hy, he⟩
    obtain rfl := hin he
    exact ht.not_ge ((mem_uIcc.mp hy).elim
      (fun h' => h'.2.trans hct) (fun h' => h'.2.trans hx))
  have ht (t) (ht : T < t) : f t ∉ range g ∧ f t ∉ range h :=
    ⟨hout t ht _ hta, hout t ht _ htb⟩
  obtain ⟨u,v,htu,huv,hu,hv,hn,he⟩ := crossing hf hr cg ch hi hj
    (by simpa using ha) (by simpa using hb) h1 (by simpa using hc) hm ht
  let k := piece f u v
  have ck := piece_cont hf u v
  obtain ⟨w, hw⟩ := inc_exists ck
  have hl (t) : T < Path.segment u v t := by
    have hmem : Path.segment u v t ∈ range (Path.segment u v) := mem_range_self t
    rw [Path.range_segment, segment_eq_Icc huv.le] at hmem
    exact htu.trans_le hmem.1
  have hgk (s t) : g s ≠ k t := fun e => (ht _ (hl t)).1 ⟨s,e⟩
  have hhk (s t) : h s ≠ k t := fun e => (ht _ (hl t)).2 ⟨s,e⟩
  have hne := wind_change (o := o) ck hw hi hj h1 hgk hhk (by simpa [g,h] using hn)
  have hp : g 0 ∈ (closedBall o r)ᶜ \ range k :=
    ⟨by simpa [g] using ha, by rintro ⟨t,hz⟩; exact hgk 0 t hz.symm⟩
  have hq : h 0 ∈ (closedBall o r)ᶜ \ range k :=
    ⟨by simpa [h] using hb, by rintro ⟨t,hz⟩; exact hhk 0 t hz.symm⟩
  obtain ⟨L,R,hs,hL,hR⟩ :=
    wind_split ck hw (by simpa using hu) (by simpa using hv) hp hq hne
  refine ⟨u,v,L,R,htu,huv,he,hs.trim (trim_piece huv ?_ ?_), ?_, ?_⟩
  · exact fun h => h hu
  · exact fun h => h hv
  · simpa [g] using hL
  · simpa [h] using hR

/-! ## Ordering the cuts and exhausting the curve -/

section

variable {D S L R : Set ℂ}

lemma Split.part (h : Split D S L R) (hs : S ⊆ D)
    (hD : IsPreconnected D) {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hc : L ∪ S ⊆ U ∪ V) (he : (L ∪ S) ∩ (U ∩ V) = ∅)
    (hu' : (S ∩ U).Nonempty) (hv' : (S ∩ V) = ∅) : L ∪ S ⊆ U := by
  have hd : D ⊆ (U ∪ R) ∪ (L ∩ V) := by
    intro x hx
    by_cases hr : x ∈ R
    · exact .inl (.inr hr)
    have hx' : x ∈ L ∪ S := by
      by_cases ht : x ∈ S
      · exact .inr ht
      exact .inl ((h.cover ⟨hx,ht⟩).resolve_right hr)
    rcases hc hx' with ha | ha
    · exact .inl (.inl ha)
    exact .inr ⟨hx'.resolve_right (fun ht => notMem_empty x
      (hv' ▸ (show x ∈ S ∩ V from ⟨ht,ha⟩))), ha⟩
  intro x hx
  rcases hc hx with hu'' | hv''
  · exact hu''
  have hl := hx.resolve_right (fun ht => notMem_empty x
    (hv' ▸ (show x ∈ S ∩ V from ⟨ht,hv''⟩)))
  obtain ⟨z, hz, hz'⟩ := hu'
  obtain ⟨y, _, hy, hy', hy''⟩ := hD (U ∪ R) (L ∩ V) (hu.union h.oright)
    (h.ol.inter hv) hd ⟨z, hs hz, .inl hz'⟩ ⟨x, (h.left hl).1, hl, hv''⟩
  rcases hy with hy | hy
  · exact False.elim (notMem_empty y
      (he ▸ (show y ∈ (L ∪ S) ∩ (U ∩ V) from ⟨.inl hy', hy, hy''⟩)))
  exact False.elim (disjoint_left.mp h.dis hy' hy)

/-- Each open side joined to the separating set is connected. -/
lemma Split.side (h : Split D S L R) (hs : S ⊆ D)
    (hs' : IsConnected S) (hD : IsPreconnected D) : IsPreconnected (L ∪ S) := by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U V hu hv hc he
  have he' : S ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset_empty ((show S ∩ (U ∩ V) ⊆ (L ∪ S) ∩ (U ∩ V) from
      fun _ hx => ⟨.inr hx.1,hx.2⟩).trans he.subset)
  have hh := isPreconnected_iff_subset_of_disjoint.mp hs'.2 U V hu hv
    (subset_union_right.trans hc) he'
  obtain ⟨z,hz⟩ := hs'.1
  rcases hh with ha | ha
  · left
    apply h.part hs hD hu hv hc he ⟨z, hz, ha hz⟩
    exact eq_empty_of_subset_empty ((show S ∩ V ⊆ S ∩ (U ∩ V) from
      fun _ hx => ⟨hx.1,ha hx.1,hx.2⟩).trans he'.subset)
  right
  apply h.part hs hD hv hu (by rw [union_comm V U]; exact hc)
    (by rw [inter_comm V U]; exact he) ⟨z,hz,ha hz⟩
  exact eq_empty_of_subset_empty ((show S ∩ U ⊆ S ∩ (U ∩ V) from
    fun _ hx => ⟨hx.1,hx.2,ha hx.1⟩).trans he'.subset)

/-- One closed side of a cut, with a marked time on its boundary. -/
structure Bank (f : ℝ → ℂ) (D : Set ℂ) where
  wall : Set ℂ
  inner : Set ℂ
  outer : Set ℂ
  mark : ℝ
  last : ℝ
  cut : Split D wall inner outer
  sub : wall ⊆ D
  conn : IsConnected wall
  point : f mark ∈ wall
  past : ∀ t, f t ∈ wall → t ≤ last

variable {f : ℝ → ℂ}

def Bank.body (A : Bank f D) := A.inner ∪ A.wall

lemma Bank.subD (A : Bank f D) : A.body ⊆ D :=
  union_subset (fun _ h => (A.cut.left h).1) A.sub

lemma Bank.tag (A : Bank f D) : f A.mark ∈ A.body := .inr A.point

def start (hi : Function.Injective f) (hd : IsOpen D) (a : ℝ) (ha : f a ∈ D) :
    Bank f D where
  wall := {f a}
  inner := ∅
  outer := D \ {f a}
  mark := a
  last := a
  cut := ⟨isOpen_empty, hd.sdiff isClosed_singleton, empty_subset _, Subset.rfl,
    by simp, subset_union_right⟩
  sub := singleton_subset_iff.mpr ha
  conn := isConnected_singleton
  point := rfl
  past _ ht := (hi ht).le

def bankOf (hf : Continuous f) (hi : Function.Injective f)
    {u v : ℝ} (huv : u < v) (hd : ∀ t ∈ Ioo u v, f t ∈ D)
    (hs : Split D (f '' Ioo u v) L R) : Bank f D where
  wall := f '' Ioo u v
  inner := L
  outer := R
  mark := (u + v) / 2
  last := v
  cut := hs
  sub := image_subset_iff.mpr hd
  conn := (isConnected_Ioo huv).image f hf.continuousOn
  point := mem_image_of_mem f ⟨by linarith, by linarith⟩
  past := by
    rintro t ⟨x,hx,he⟩
    exact (hi he) ▸ hx.2.le

/-- A new wall separating the two marks leaves each entire old bank on its own side. -/
lemma Bank.nested (A B : Bank f D) (hD : IsPreconnected D)
    (hab : Disjoint A.body B.body)
    (hs : Split D S L R) (hc : IsPreconnected S)
    (hd : S ⊆ D \ A.wall) (ha : f A.mark ∈ L) (hb : f B.mark ∈ R) :
    A.body ⊆ L := by
  have hso : S ⊆ A.outer := by
    rcases hc.subset_or_subset A.cut.ol A.cut.oright A.cut.dis
      (hd.trans A.cut.cover) with h | h
    · have hside := A.cut.swap.side A.sub A.conn hD
      have hsub : A.outer ∪ A.wall ⊆ D \ S := by
        rintro x (hx|hx)
        · exact ⟨(A.cut.right hx).1, fun hx' => disjoint_left.mp A.cut.dis (h hx') hx⟩
        exact ⟨A.sub hx, fun hx' => (hd hx').2 hx⟩
      have hleft := hside.subset_left_of_subset_union hs.ol hs.oright hs.dis
        (hsub.trans hs.cover) ⟨f A.mark, .inr A.point, ha⟩
      have hx : f B.mark ∈ A.body → f B.mark ∈ B.body → False := fun h => disjoint_left.mp hab h
      have hb' : f B.mark ∈ A.outer :=
        (A.cut.cover ⟨B.subD B.tag, fun hz => hx (.inr hz) B.tag⟩).resolve_left
          (fun hz => hx (.inl hz) B.tag)
      exact False.elim (disjoint_left.mp hs.dis (hleft (.inl hb')) hb)
    exact h
  have hsep : A.body ⊆ D \ S := by
    intro x hx
    refine ⟨A.subD hx, fun hz => ?_⟩
    rcases hx with hx | hx
    · exact disjoint_left.mp A.cut.dis hx (hso hz)
    exact (hd hz).2 hx
  exact (A.cut.side A.sub A.conn hD).subset_left_of_subset_union hs.ol hs.oright
    hs.dis (hsep.trans hs.cover) ⟨_, A.tag, ha⟩

lemma Split.before (hf : Continuous f) (hi : Function.Injective f)
    {u v q : ℝ} (hq : q < u) (hs : Split D (f '' Ioo u v) L R)
    (hq' : f q ∈ D → f q ∈ L) {t : ℝ} (ht : t ≤ q) (hp : MapsTo f (Icc t q) D) :
    f t ∈ L := by
  have hconn := (show IsPreconnected (Icc t q) from isPreconnected_Icc).image f hf.continuousOn
  have hsub : f '' Icc t q ⊆ D \ f '' Ioo u v := by
    rintro x ⟨s,hs',rfl⟩
    refine ⟨hp hs', ?_⟩
    rintro ⟨s',hs'',he⟩
    exact (hs'.2.trans_lt hq).not_ge ((hi he) ▸ hs''.1.le)
  have ha := right_mem_Icc.mpr ht
  exact hconn.subset_left_of_subset_union hs.ol hs.oright hs.dis
    (hsub.trans hs.cover) ⟨f q,mem_image_of_mem f ha,hq' (hp ha)⟩
    (mem_image_of_mem f (left_mem_Icc.mpr ht))

/-- Two disjoint closed sides, each carrying an earlier point. -/
structure Stage (f : ℝ → ℂ) (o : ℂ) (r : ℝ) where
  A : Bank f (closedBall o r)ᶜ
  B : Bank f (closedBall o r)ᶜ
  apart : Disjoint A.body B.body
  gap : ∃ c, f c ∈ ball o r ∧
    ((A.mark < c ∧ c < B.mark) ∨ (B.mark < c ∧ c < A.mark))

variable {o : ℂ} {r : ℝ}

structure Grows (s s' : Stage f o r) (q : ℝ) : Prop where
  left : s.A.body ⊆ s'.A.body
  right : s.B.body ⊆ s'.B.body
  il : s.A.inner ⊆ s'.A.inner
  ir : s.B.inner ⊆ s'.B.inner
  covers : ∀ t ≤ q, MapsTo f (Icc t q) (closedBall o r)ᶜ →
    f t ∈ s'.A.inner ∪ s'.B.inner

lemma dis_body {A : Bank f D} (hs : Split D S L R) (h : A.body ⊆ R) :
    Disjoint (L ∪ S) A.body := by
  apply disjoint_left.mpr
  rintro x (hx|hx) hy
  · exact disjoint_left.mp hs.dis hx (h hy)
  exact (hs.right (h hy)).2 hx

lemma Bank.before (A : Bank f D) {T u v : ℝ} (h : A.last < T)
    (hu : T < u) (hs : ∀ t ∈ Ioo u v, f t ∈ D) : f '' Ioo u v ⊆ D \ A.wall := by
  rintro x ⟨t,ht,rfl⟩
  exact ⟨hs t ht, fun hw => (h.trans (hu.trans ht.1)).not_ge (A.past t hw)⟩

/-- Choose one later separator. Keep the closed side that covers the next rational
time and the previous bank on the opposite side. -/
theorem advance (hf : Continuous f) (hi : Function.Injective f)
    (hr : ∀ z ∈ ball o r, Returns f z) (hD : IsPreconnected (closedBall o r)ᶜ)
    (s : Stage f o r) (q : ℝ) : ∃ s', Grows s s' q := by
  obtain ⟨c, hc, hgap⟩ := s.gap
  obtain ⟨T,hT,hT'⟩ := hr (f c) hc _ (isOpen_ball.mem_nhds hc) (max (max s.A.last s.B.last) q)
  obtain ⟨hAB,hq⟩ := max_lt_iff.mp hT
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hAB
  have hta := (s.A.past _ s.A.point).trans_lt ha
  have htb := (s.B.past _ s.B.point).trans_lt hb
  obtain ⟨u,v,L,R,hu,huv,hout,hs,hL,hR⟩ := excursion hf hi hr (s.A.sub s.A.point)
    (s.B.sub s.B.point) hc hgap hta.le htb.le
  have hc' := (show IsPreconnected (Ioo u v) from isPreconnected_Ioo).image f hf.continuousOn
  have hleft := s.A.nested s.B hD s.apart hs hc' (s.A.before ha hu hout) hL hR
  have hright := s.B.nested s.A hD s.apart.symm hs.swap hc' (s.B.before hb hu hout) hR hL
  have hmid : T < (u+v)/2 := by linarith
  have hqu := hq.trans hu
  by_cases he : f q ∈ R
  · let B := bankOf hf hi huv hout hs.swap
    let p : Stage f o r := ⟨s.A, B, (dis_body hs.swap hleft).symm,
      T,hT',.inl ⟨hta,hmid⟩⟩
    refine ⟨p,Subset.rfl,hright.trans subset_union_left,Subset.rfl,
      subset_union_left.trans hright,fun _ ht hp => .inr ?_⟩
    exact hs.swap.before hf hi hqu (fun _ => he) ht hp
  let A := bankOf hf hi huv hout hs
  let p : Stage f o r := ⟨A, s.B, dis_body hs hright,T,hT',.inr ⟨htb,hmid⟩⟩
  have he' (hx : f q ∈ (closedBall o r)ᶜ) : f q ∈ L := by
    apply Or.resolve_right _ he
    apply hs.cover
    refine ⟨hx, ?_⟩
    rintro ⟨t,ht,ht'⟩
    exact hqu.not_ge ((hi ht') ▸ ht.1.le)
  refine ⟨p,hleft.trans subset_union_left,Subset.rfl,subset_union_left.trans hleft,
    Subset.rfl, fun _ ht hp => .inl ?_⟩
  exact hs.before hf hi hqu he' ht hp

/-- Diagonalize over rational times. No assumptions on the shape of E are needed. -/
theorem obstruct (hf : Continuous f) (hi : Function.Injective f)
    (hr : ∀ z ∈ ball o r, Returns f z) (hD : IsPreconnected (closedBall o r)ᶜ)
    (p : Stage f o r) {E : Set ℂ} (hE : IsPreconnected E) (hX : E ⊆ range f)
    (hd : E ⊆ (closedBall o r)ᶜ) (ha : f p.A.mark ∈ E) (hb : f p.B.mark ∈ E) :
    False := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  choose step hstep using advance hf hi hr hD
  let s : ℕ → Stage f o r := Nat.rec p (fun n t => step t (q n))
  have hg (n) : Grows (s n) (s (n+1)) (q n) := hstep (s n) (q n)
  have hL : Monotone (fun n => (s n).A.body) :=
    monotone_nat_of_le_succ (fun n => (hg n).left)
  have hR : Monotone (fun n => (s n).B.body) :=
    monotone_nat_of_le_succ (fun n => (hg n).right)
  have hsep (i j : ℕ) : Disjoint (s i).A.body (s j).B.body :=
    ((s (max i j)).apart).mono (hL (le_max_left _ _)) (hR (le_max_right _ _))
  let U := ⋃ n, (s n).A.inner
  let V := ⋃ n, (s n).B.inner
  have hu : IsOpen U := isOpen_iUnion (fun n => (s n).A.cut.ol)
  have hv : IsOpen V := isOpen_iUnion (fun n => (s n).B.cut.ol)
  have huv : Disjoint U V :=
    disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
      (hsep i j).mono subset_union_left subset_union_left
  have he : E ⊆ U ∪ V := by
    intro z hz
    obtain ⟨t, rfl⟩ := hX hz
    have ht : f ⁻¹' (closedBall o r)ᶜ ∈ 𝓝 t :=
      (isClosed_closedBall.isOpen_compl.preimage hf).mem_nhds (hd hz)
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
    obtain ⟨w, hw, hw'⟩ := exists_rat_btwn hab.2
    obtain ⟨n,rfl⟩ := hq w
    have hm : MapsTo f (Icc t (q n : ℝ)) (closedBall o r)ᶜ :=
      fun _ hx => hsub ⟨hab.1.trans_le hx.1, hx.2.trans_lt hw'⟩
    rcases (hg n).covers t hw.le hm with hl | hr'
    · exact .inl (mem_iUnion.mpr ⟨n+1,hl⟩)
    exact .inr (mem_iUnion.mpr ⟨n+1,hr'⟩)
  rcases hE.subset_or_subset hu hv huv he with h | h
  · obtain ⟨n,hn⟩ := mem_iUnion.mp (h hb)
    exact disjoint_left.mp (hsep n 0) (.inl hn) p.B.tag
  obtain ⟨n,hn⟩ := mem_iUnion.mp (h ha)
  exact disjoint_left.mp (hsep 0 n) p.A.tag (.inl hn)

theorem separated (hf : Continuous f) (hi : Function.Injective f)
    (hr : ∀ z ∈ ball o r, Returns f z) (hD : IsPreconnected (closedBall o r)ᶜ)
    {E : Set ℂ} (hE : IsPreconnected E) (hX : E ⊆ range f)
    (hd : E ⊆ (closedBall o r)ᶜ) {a b c : ℝ} (ha : f a ∈ E) (hb : f b ∈ E)
    (hc : f c ∈ ball o r) (hac : a < c) (hcb : c < b) : False := by
  let A := start hi isClosed_closedBall.isOpen_compl a (hd ha)
  let B := start hi isClosed_closedBall.isOpen_compl b (hd hb)
  have hne := hi.ne (hac.trans hcb).ne
  have hdis : Disjoint A.body B.body := by simp [A,B,Bank.body,start,hne]
  let p : Stage f o r := ⟨A,B,hdis,c,hc,.inl ⟨hac,hcb⟩⟩
  exact obstruct hf hi hr hD p hE hX hd ha hb

end

/-! ## Finding a recurrent disk away from a given point -/

/-- Polar coordinates on the open exterior. -/
lemma exterior (o : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (closedBall o r)ᶜ := by
  let p (x : ℝ × ℂ) := o + x.1 • x.2
  have hp : Continuous p := by unfold p; fun_prop
  have he : p '' (Ioi r ×ˢ sphere (0:ℂ) 1) = (closedBall o r)ᶜ := by
    ext z
    rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm]
    constructor
    · rintro ⟨⟨t,w⟩, ⟨ht,hw⟩, rfl⟩
      change r < t at ht
      have hw' : ‖w‖ = 1 := by simpa [mem_sphere] using hw
      simp [p, hw', Real.norm_eq_abs, abs_of_pos (hr.trans ht), ht]
    intro hz
    have hn := (hr.trans hz).ne'
    refine ⟨(‖z - o‖, ‖z - o‖⁻¹ • (z - o)), ⟨hz, ?_⟩, ?_⟩
    · simp [hn]
    change o + ‖z - o‖ • (‖z - o‖⁻¹ • (z - o)) = z
    rw [smul_inv_smul₀ hn, add_sub_cancel]
  rw [← he]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere (by simp) _ _)).image p hp.continuousOn

lemma antipodes (g : Circle → ℝ) (hg : Continuous g) : ∃ z, g z = g (-z) := by
  obtain ⟨a,ha⟩ : ∃ a, g a ≤ g (-a) := by
    rcases le_total (g 1) (g (-1)) with h | h
    · exact ⟨1,h⟩
    exact ⟨-1, by simpa⟩
  obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ a) (mem_univ (-a))
    hg.continuousOn (g := fun z => g (-z)) (hg.comp continuous_neg).continuousOn ha
    (by simpa)
  exact ⟨x,hx⟩

/-- A compact arc cannot contain an open disk. -/
lemma no_disk {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f)
    {a b : ℝ} {U : Set ℂ} (hu : IsOpen U) (hne : U.Nonempty)
    (h : U ⊆ f '' Icc a b) : False := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hz)
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  let p (w : Circle) := z + (d : ℂ) * (w : ℂ)
  have hp : Continuous p := by unfold p; fun_prop
  let F (t : Icc a b) := f t
  have he : IsEmbedding F :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding
      (hi.comp Subtype.val_injective)).isEmbedding
  have hpre (w : Circle) : ∃ t : Icc a b, F t = p w := by
    have hm : p w ∈ ball z r := by
      simp [p, mem_ball, dist_eq_norm, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos hd, hd']
    obtain ⟨t,ht,ht'⟩ := h (hb hm)
    exact ⟨⟨t,ht⟩,ht'⟩
  choose k hk using hpre
  have hcont : Continuous k := he.continuous_iff.mpr (hp.congr fun w => (hk w).symm)
  obtain ⟨w,hw⟩ := antipodes _ (continuous_subtype_val.comp hcont)
  have heq : p w = p (-w) := (hk w).symm.trans
    ((congrArg F (Subtype.ext hw)).trans (hk (-w)))
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hw' := mul_left_cancel₀ hd0 (add_left_cancel heq)
  rw [Circle.coe_neg] at hw'
  exact Circle.coe_ne_zero w (by linear_combination hw' / 2)

lemma misses {f : ℝ → ℂ} {z : ℂ} (h : ¬ Returns f z) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ T : ℝ, ∀ t > T, f t ∉ U := by
  unfold Returns at h
  push Not at h
  obtain ⟨U,hu,T,ht⟩ := h
  exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu,
    T, fun t h' hm => ht t h' (interior_subset hm)⟩

lemma misses_open (f : ℝ → ℂ) : IsOpen {z | ¬ Returns f z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨U,hu,hz',T,ht⟩ := misses hz
  apply mem_of_superset (hu.mem_nhds hz')
  intro y hy h
  obtain ⟨t,ht',hmem⟩ := h U (hu.mem_nhds hy) T
  exact ht t ht' hmem

/-- The two end limit sets cover the plane. -/
lemma ends {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f)
    (hd : Dense (range f)) (z : ℂ) : Returns f z ∨ Returns (fun t => f (-t)) z := by
  by_contra! hn
  obtain ⟨U,hu,hu',a,ha⟩ := misses hn.1
  obtain ⟨V,hv,hv',b,hb⟩ := misses hn.2
  apply no_disk hf hi (a := -b) (b := a) (hu.inter hv) ⟨z,hu',hv'⟩
  intro y hy
  by_contra hm
  have hc := ((show IsCompact (Icc (-b) a) from isCompact_Icc).image hf).isClosed
  obtain ⟨_, ⟨t,rfl⟩, ⟨ht, ht'⟩, hnot⟩ := hd.exists_mem_open ((hu.inter hv).sdiff hc) ⟨y,hy,hm⟩
  apply hnot
  refine ⟨t, ⟨?_,le_of_not_gt fun h => ha t h ht⟩, rfl⟩
  by_contra! h
  exact hb (-t) (by linarith) (by simpa)

/-- Pick an end returning to x and to a nonempty open set. -/
lemma choose_end {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f)
    (hd : Dense (range f)) (x : ℂ) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Function.Injective g ∧ range g = range f ∧
      Returns g x ∧ ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, Returns g z := by
  by_cases h : ∀ z, Returns f z
  · exact ⟨f,hf,hi,rfl,h x,univ,isOpen_univ,univ_nonempty,fun z _ => h z⟩
  push Not at h
  obtain ⟨y,hy⟩ := h
  let g (t : ℝ) := f (-t)
  by_cases hg : Returns g x
  · refine ⟨g, hf.comp continuous_neg, hi.comp neg_injective,
      neg_surjective.range_comp f, hg, _, misses_open f, ⟨y,hy⟩, ?_⟩
    exact fun z hz => (ends hf hi hd z).resolve_left hz
  refine ⟨f,hf,hi,rfl,(ends hf hi hd x).resolve_right hg,
    _,misses_open g,⟨x,hg⟩,?_⟩
  exact fun z hz => (ends hf hi hd z).resolve_right hz

lemma disk_away (x : ℂ) {U : Set ℂ} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ (o : ℂ) (r : ℝ), 0 < r ∧ x ∉ closedBall o r ∧ ball o r ⊆ U := by
  obtain ⟨o,ho,hx⟩ : (U \ {x}).Nonempty := by
    by_contra h
    have hs : U ⊆ {x} := fun z hz => Classical.byContradiction fun he => h ⟨z,hz,he⟩
    obtain ⟨y,hy⟩ := hn
    have hy' : y = x := hs hy
    exact not_isOpen_singleton x ((Subset.antisymm hs
      (singleton_subset_iff.mpr (hy' ▸ hy))) ▸ hu)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hu.sdiff isClosed_singleton).mem_nhds (show o ∈ U \ {x} from ⟨ho,hx⟩))
  exact ⟨o,r,hr,fun h => (hsub h).2 rfl,fun _ h => (hsub (ball_subset_closedBall h)).1⟩

/-- One neighbourhood of x excludes every connected neighbourhood of x. -/
theorem forbidden {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f)
    (hd : Dense (range f)) (x : ℂ) :
    ∃ D : Set ℂ, IsOpen D ∧ x ∈ D ∧
      ∀ E : Set ℂ, IsPreconnected E → E ⊆ range f → E ⊆ D → x ∈ E →
        ∀ U ∈ 𝓝 x, range f ∩ U ⊆ E → False := by
  obtain ⟨g,cg,ig,hg,hx,U,hu,hn,ht⟩ := choose_end hf hi hd x
  obtain ⟨o,r,hr,hout,hsub⟩ := disk_away x hu hn
  refine ⟨_,isClosed_closedBall.isOpen_compl,hout,?_⟩
  intro E he hs he' hx' V hv hv'
  have hE : E ⊆ range g := hg.symm ▸ hs
  obtain ⟨a,ha⟩ := hE hx'
  have hor := mem_ball_self hr (x := o)
  obtain ⟨c,hac,hc⟩ := ht o (hsub hor) _ (isOpen_ball.mem_nhds hor) a
  obtain ⟨b,hcb,hb⟩ := hx _ hv c
  exact separated cg ig (fun _ hz => ht _ (hsub hz)) (exterior o hr) he hE he'
    (ha.symm ▸ hx' : g a ∈ E)
    (hv' ⟨by rw [← hg]; exact mem_range_self b,hb⟩ : g b ∈ E) hc hac hcb

end PlaneLine
end

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_511926.main := by
  intro f hf hi hd x hx
  let e : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let p : range f → ℂ := fun y => e y.val
  have hp : Continuous p := e.continuous.comp continuous_subtype_val
  have hden : DenseRange (e ∘ f) :=
    e.surjective.denseRange.comp (show DenseRange f from hd) e.continuous
  obtain ⟨D,ho,hm,hD⟩ := PlaneLine.forbidden (e.continuous.comp hf)
    (e.injective.comp hi) hden (p x)
  obtain ⟨V,hv,hxv,hconn,hsub⟩ := hx (p ⁻¹' D) ((ho.preimage hp).mem_nhds hm)
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp hv
  have hE : p '' V ⊆ range (e ∘ f) := by
    rw [range_comp]
    rintro y ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have hxU : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U from he.symm ▸ hxv
  have hx' : p x ∈ e.symm ⁻¹' U := by simpa [p] using hxU
  apply hD (p '' V) (hconn.2.image p hp.continuousOn) hE
    (image_subset_iff.mpr hsub) (mem_image_of_mem p hxv) _
    ((hu.preimage e.symm.continuous).mem_nhds hx')
  rintro y ⟨⟨t,rfl⟩,ht⟩
  refine ⟨⟨f t,mem_range_self t⟩,?_,rfl⟩
  rw [← he]
  change f t ∈ U
  simpa using ht
