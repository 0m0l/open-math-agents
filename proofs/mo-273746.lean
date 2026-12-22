import OMAStatements.S_mo_273746

open OMA.S_mo_273746 Metric Filter

private abbrev V := WithLp 2 (ℝ × ℝ)
private abbrev X := {v : V // v.snd ∈ Set.Icc (0 : ℝ) 1}
private def pt (a b : ℝ) (h : b ∈ Set.Icc (0 : ℝ) 1) : X :=
  ⟨WithLp.toLp 2 (a,b), h⟩
private lemma ds (a b : X) : dist a b ^ 2 =
    (a.val.fst - b.val.fst)^2 + (a.val.snd - b.val.snd)^2 := by
  change dist a.val b.val ^ 2 = _
  rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]
private lemma db (a b : X) : |a.val.fst - b.val.fst| ≤ dist a b ∧
    dist a b ≤ |a.val.fst - b.val.fst| + 1 := by
  have h := ds a b
  have ha := a.property
  have hb := b.property
  have hc : |a.val.snd - b.val.snd| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
  have hd := sq_abs (a.val.fst - b.val.fst)
  have he := sq_abs (a.val.snd - b.val.snd)
  constructor <;> nlinarith [dist_nonneg (x := a) (y := b),
    abs_nonneg (a.val.fst-b.val.fst), abs_nonneg (a.val.snd-b.val.snd)]
private lemma lineHyp (w x y z : ℝ) :
    min (gromovProduct w x z) (gromovProduct w y z) ≤ gromovProduct w x y := by
  simp only [gromovProduct, Real.dist_eq, abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith
private lemma hyp : IsHyperbolic X 2 := by
  intro w x y z
  let G (a b : X) := gromovProduct w.val.fst a.val.fst b.val.fst
  have h (a b : X) : G a b - 1 ≤ gromovProduct w a b ∧ gromovProduct w a b ≤ G a b + 1 := by
    have h1 := db a w
    have h2 := db b w
    have h3 := db a b
    simp only [G, gromovProduct, Real.dist_eq]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  have hm : min (gromovProduct w x z) (gromovProduct w y z) ≤ min (G x z) (G y z) + 1 := by
    rcases le_total (G x z) (G y z) with hxy | hyx
    · rw [min_eq_left hxy]
      linarith [min_le_left (gromovProduct w x z) (gromovProduct w y z), (h x z).2]
    · rw [min_eq_right hyx]
      linarith [min_le_right (gromovProduct w x z) (gromovProduct w y z), (h y z).2]
  linarith [lineHyp w.val.fst x.val.fst y.val.fst z.val.fst, (h x y).1]
private lemma geo : IsGeodesicSpace X := by
  intro x y
  by_cases h : x = y
  · subst y
    refine ⟨fun _ => x, rfl, rfl, ?_⟩
    simp
  have hd : 0 < dist x y := dist_pos.mpr h
  let f (t : ℝ) := AffineMap.lineMap x.val y.val (t / dist x y)
  have hf (t : ℝ) (ht : t ∈ Set.Icc 0 (dist x y)) : (f t).snd ∈ Set.Icc (0 : ℝ) 1 := by
    have ht0 : 0 ≤ t / dist x y := div_nonneg ht.1 hd.le
    have ht1 : t / dist x y ≤ 1 := (div_le_one hd).mpr ht.2
    have hx := x.property
    have hy := y.property
    change 0 ≤ (f t).snd ∧ (f t).snd ≤ 1
    simp only [f, AffineMap.lineMap_apply_module, WithLp.add_snd, WithLp.smul_snd, smul_eq_mul]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hx.1,
      mul_nonneg ht0 hy.1, mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.2),
      mul_nonneg ht0 (sub_nonneg.mpr hy.2)]
  let g (t : ℝ) : X := if ht : t ∈ Set.Icc 0 (dist x y) then ⟨f t, hf t ht⟩ else x
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g, f, hd.le]
  · simp [g, f, hd.le, hd.ne']
  · intro s hs t ht
    simp only [g, dif_pos hs, dif_pos ht]
    simp only [Subtype.dist_eq, f, dist_lineMap_lineMap, Real.dist_eq]
    rw [← sub_div, abs_div]
    change |s-t| / |dist x y| * dist x y = _
    rw [abs_of_pos hd]
    field_simp
private def r (t : ℝ) : X := pt t 0 (by norm_num)
private def p (x : X) : X := pt 0 x.val.snd x.property
private lemma ray : IsGeodesicRay r := by
  intro s t _ _
  have h := ds (r s) (r t)
  change dist (r s) (r t) ^ 2 = (s-t)^2 + (0-0)^2 at h
  nlinarith [dist_nonneg (x := r s) (y := r t), abs_nonneg (s-t), sq_abs (s-t)]
private lemma bus (x : X) : busemann r x = -x.val.fst := by
  apply Tendsto.limUnder_eq
  rw [Metric.tendsto_atTop]
  intro e he
  refine ⟨x.val.fst + 1/e + 1, fun t ht => ?_⟩
  have hx := x.property
  have h := ds x (r t)
  change dist x (r t)^2 = (x.val.fst-t)^2 + (x.val.snd-0)^2 at h
  have hp : 0 < 1/e := one_div_pos.mpr he
  have hmul : 1 ≤ e * (t-x.val.fst) := by
    have h2 : 1/e ≤ t-x.val.fst := by linarith
    have := mul_le_mul_of_nonneg_left h2 he.le
    rwa [mul_one_div_cancel he.ne'] at this
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith [dist_nonneg (x := x) (y := r t), sq_nonneg (x.val.snd)]
  · by_contra! hn
    have hs : (t-x.val.fst+e)^2 ≤ dist x (r t)^2 :=
      (sq_le_sq₀ (by linarith) dist_nonneg).2 (by linarith)
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), mul_pos he he]
private lemma proj : IsNearestProj (horosphere r) p := by
  intro x
  constructor
  · change busemann r (p x) = 0
    rw [bus]
    change -(0:ℝ) = 0
    norm_num
  intro h hh hn
  change busemann r h = 0 at hh
  rw [bus, neg_eq_zero] at hh
  have hne : h.val.snd ≠ x.val.snd := by
    intro he
    apply hn
    apply Subtype.ext
    apply (WithLp.ofLp_injective 2)
    apply Prod.ext
    · exact hh
    · exact he
  have h1 := ds x (p x)
  have h2 := ds x h
  change dist x (p x)^2 = (x.val.fst-0)^2 + (x.val.snd-x.val.snd)^2 at h1
  rw [hh] at h2
  nlinarith [dist_nonneg (x := x) (y := p x), dist_nonneg (x := x) (y := h),
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))]
private def path (t : ℝ) : X := pt (-2) (max 0 (min 1 t)) ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
private lemma path_snd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (path t).val.snd = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]
private lemma path_dist (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (path s) (path t) = dist s t ∧ dist (p (path s)) (p (path t)) = dist s t := by
  have h1 := ds (path s) (path t)
  have h2 := ds (p (path s)) (p (path t))
  change dist (path s) (path t)^2 = ((-2:ℝ)-(-2))^2 + ((path s).val.snd-(path t).val.snd)^2 at h1
  change dist (p (path s)) (p (path t))^2 = ((0:ℝ)-0)^2 + ((path s).val.snd-(path t).val.snd)^2 at h2
  rw [path_snd s hs, path_snd t ht] at h1 h2
  rw [Real.dist_eq]
  constructor <;> nlinarith [dist_nonneg (x := path s) (y := path t), dist_nonneg (x := p (path s)) (y := p (path t)), sq_abs (s-t), abs_nonneg (s-t)]
private lemma lip : LipschitzOnWith 1 path (Set.Icc 0 1) :=
  LipschitzOnWith.of_dist_le_mul fun s hs t ht => by simpa using (path_dist s t hs ht).1.le
private lemma away : ∀ t ∈ Set.Icc (0:ℝ) 1, path t ∉ horoball r ∧ 1 ≤ infDist (path t) (horosphere r) := by
  intro t ht
  constructor
  · change ¬ busemann r (path t) ≤ 0
    rw [bus]
    change ¬ -(-2:ℝ) ≤ 0
    norm_num
  · apply (le_infDist ⟨p (path t), (proj (path t)).1⟩).mpr
    intro h hh
    change busemann r h = 0 at hh
    rw [bus, neg_eq_zero] at hh
    have hd := (db (path t) h).1
    change |(-2:ℝ)-h.val.fst| ≤ _ at hd
    rw [hh] at hd
    norm_num at hd
    linarith
theorem OMA.solution : type_of% @OMA.S_mo_273746.main := by
  have h := path_dist 0 1 (by norm_num) (by norm_num)
  have hv : eVariationOn path (Set.Icc 0 1) ≤ 1 := by
    have hh := lip.comp_eVariationOn_le (g := id) (Set.mapsTo_id _)
    simpa using hh
  have hp : 1 ≤ eVariationOn (p ∘ path) (Set.Icc 0 1) := by
    have hh := eVariationOn.edist_le (p ∘ path) (s := Set.Icc (0:ℝ) 1) (x := 0) (y := 1) (by norm_num) (by norm_num)
    simpa [Function.comp_apply, edist_dist, h.2, Real.dist_eq] using hh
  constructor
  · intro H
    obtain ⟨a,ha,hc⟩ := H X 2 hyp geo r ray p proj
    have hh := hc 1 (by norm_num) path lip.continuousOn away
    have hlt : ENNReal.ofReal (Real.exp (-(a*1))) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
      linarith
    exact (not_le_of_gt hlt) (by simpa using hp.trans (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity))))
  · intro H
    obtain ⟨a,ha,hc⟩ := H X 2 hyp geo r ray p proj
    have hh := hc 1 (by norm_num) path lip.continuousOn away
    rw [h.1, h.2] at hh
    norm_num [Real.dist_eq] at hh
    exact ha.not_ge hh
