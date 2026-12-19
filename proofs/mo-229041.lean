import OMAStatements.S_mo_229041

/-
Crux. On the Euclidean plane E, define D(x,y) as the minimum of
dist(x,y) + angle(x,y) and ‖x‖ + ‖y‖. For every x,y : E and every
t : ℝ, there exists ε > 0 such that for all a,b : ℝ with
t - ε < a ≤ b < t + ε, the D-variation of lineMap x y on [a,b]
equals the D-distance between its values at a and b.
-/

noncomputable section

open Set Filter InnerProductGeometry
open scoped NNReal ENNReal BigOperators Topology

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def angularCost (x y : E) : ℝ := dist x y + angle x y

private def radialCost (x y : E) : ℝ := ‖x‖ + ‖y‖

private def shortcut (x y : E) : ℝ := min (angularCost x y) (radialCost x y)

private theorem dist_le_shortcut (x y : E) : dist x y ≤ shortcut x y := by
  apply le_min
  · exact le_add_of_nonneg_right (angle_nonneg _ _)
  · simpa [radialCost] using dist_triangle x 0 y

private theorem shortcut_self (x : E) : shortcut x x = 0 := by
  by_cases hx : x = 0
  · subst x
    exact le_antisymm (by simpa [radialCost, shortcut] using min_le_right (angularCost 0 0) (radialCost 0 0))
      (by simpa using dist_le_shortcut (0 : E) 0)
  · simp [shortcut, angularCost, angle_self hx, radialCost, norm_nonneg]

private theorem shortcut_comm (x y : E) : shortcut x y = shortcut y x := by
  rw [shortcut, shortcut, angularCost, angularCost, dist_comm x y, angle_comm x y,
    radialCost, radialCost, add_comm ‖x‖ ‖y‖]

private theorem shortcut_triangle (x y z : E) :
    shortcut x z ≤ shortcut x y + shortcut y z := by
  unfold shortcut
  rcases le_total (angularCost x y) (radialCost x y) with h₁ | h₁ <;>
    rcases le_total (angularCost y z) (radialCost y z) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    refine (min_le_left _ _).trans ?_
    have h := angle_le_angle_add_angle x y z
    have hd := dist_triangle x y z
    unfold angularCost
    linarith
  · rw [min_eq_left h₁, min_eq_right h₂]
    refine (min_le_right _ _).trans ?_
    have h := norm_sub_norm_le x y
    have ha := angle_nonneg x y
    rw [← dist_eq_norm] at h
    unfold radialCost angularCost
    linarith
  · rw [min_eq_right h₁, min_eq_left h₂]
    refine (min_le_right _ _).trans ?_
    have h := norm_sub_norm_le z y
    have ha := angle_nonneg y z
    rw [← dist_eq_norm, dist_comm z y] at h
    unfold radialCost angularCost
    linarith
  · rw [min_eq_right h₁, min_eq_right h₂]
    refine (min_le_right _ _).trans ?_
    unfold radialCost
    linarith [norm_nonneg y]

private theorem angularCost_continuousAt {x : E} (hx : x ≠ 0) :
    ContinuousAt (fun z : E × E => angularCost z.1 z.2) (x, x) :=
  continuous_dist.continuousAt.add (continuousAt_angle hx hx)

private theorem exists_shortcut_ball (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : E, dist y x < δ → shortcut x y < ε := by
  by_cases hx : x = 0
  · subst x
    refine ⟨ε, hε, fun y hy => (min_le_right _ _).trans_lt ?_⟩
    simpa [radialCost] using hy
  · have hc : ContinuousAt (angularCost x) x :=
      (angularCost_continuousAt hx).comp ((continuous_const.prodMk continuous_id).continuousAt)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun y hy => (min_le_left _ _).trans_lt ?_⟩
    have hy' := h hy
    rw [show angularCost x x = 0 by simp [angularCost, angle_self hx], dist_zero_right,
      Real.norm_eq_abs] at hy'
    exact (le_abs_self _).trans_lt hy'

private def counterMetric : MetricSpace E where
  toPseudoMetricSpace := PseudoMetricSpace.ofDistTopology shortcut shortcut_self
    shortcut_comm shortcut_triangle (by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hs'⟩ := hs x hx
        exact ⟨ε, hε, fun y hy => hs' (show dist y x < ε by rw [dist_comm]; exact (dist_le_shortcut x y).trans_lt hy)⟩
      · intro hs x hx
        obtain ⟨ε, hε, hs'⟩ := hs x hx
        obtain ⟨δ, hδ, h⟩ := exists_shortcut_ball x hε
        exact ⟨δ, hδ, fun y hy => hs' y (h y hy)⟩)
  eq_of_dist_eq_zero := by
    intro x y h
    exact dist_eq_zero.mp (le_antisymm ((dist_le_shortcut x y).trans_eq h) dist_nonneg)

private theorem counter_edist (x y : E) :
    @edist E counterMetric.toPseudoMetricSpace.toEDist x y = ENNReal.ofReal (shortcut x y) :=
  @edist_dist E counterMetric.toPseudoMetricSpace x y

private abbrev varOn {A : Type*} [LinearOrder A] (f : A → E) (s : Set A) : ℝ≥0∞ :=
  @eVariationOn A _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace f s

private theorem shortcut_nonneg (x y : E) : 0 ≤ shortcut x y :=
  dist_nonneg.trans (dist_le_shortcut x y)

private theorem var_upper {A : Type*} [LinearOrder A] (f : A → E) (s : Set A)
    (F : A → ℝ) (L U : ℝ)
    (hl : ∀ t ∈ s, L ≤ F t) (hu : ∀ t ∈ s, F t ≤ U)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → shortcut (f u) (f v) ≤ F v - F u) :
    varOn f s ≤ ENNReal.ofReal (U - L) := by
  unfold varOn eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨p, hm, hp⟩⟩
  simp only [counter_edist, shortcut_comm (f (p (_ + 1))) (f (p _))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => shortcut_nonneg (f (p i)) (f (p (i+1))))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (F (p (i+1)) - F (p i)) :=
      Finset.sum_le_sum fun i _ => h _ (hp i) _ (hp (i+1)) (hm (Nat.le_succ i))
    _ = F (p n) - F (p 0) := Finset.sum_range_sub (fun i => F (p i)) n
    _ ≤ U - L := sub_le_sub (hu _ (hp n)) (hl _ (hp 0))

private theorem var_lower {A : Type*} [LinearOrder A] (f : A → E) {s : Set A}
    {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    ENNReal.ofReal (shortcut (f a) (f b)) ≤ varOn f s := by
  rw [← counter_edist]
  exact @eVariationOn.edist_le A _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    f s a b ha hb

private theorem lineDistAdd (x y : E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    dist (AffineMap.lineMap x y a) (AffineMap.lineMap x y c) =
      dist (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) +
      dist (AffineMap.lineMap x y b) (AffineMap.lineMap x y c) := by
  simp only [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab),
    abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
  ring

private theorem lineAngleAdd (x y : E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hb : AffineMap.lineMap x y b ≠ 0) :
    angle (AffineMap.lineMap x y a) (AffineMap.lineMap x y c) =
      angle (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) +
      angle (AffineMap.lineMap x y b) (AffineMap.lineMap x y c) := by
  apply angle_eq_angle_add_add_angle_add_of_mem_span hb
  rw [Submodule.mem_span_pair]
  rcases lt_or_eq_of_le (hab.trans hbc) with hac | hac
  · let r := (b - a) / (c - a)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac.le)
    have hr' : r ≤ 1 := (div_le_iff₀ (sub_pos.mpr hac)).mpr (by linarith)
    refine ⟨⟨1 - r, sub_nonneg.mpr hr'⟩, ⟨r, hr⟩, ?_⟩
    change (1-r) • AffineMap.lineMap x y a + r • AffineMap.lineMap x y c =
      AffineMap.lineMap x y b
    have hrc : r * (c - a) = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hac.ne')
    simp only [AffineMap.lineMap_apply_module', smul_add, smul_smul]
    calc
      _ = ((1-r)*a + r*c) • (y-x) + (1-r+r) • x := by
        rw [add_smul, add_smul]
        abel
      _ = _ := by rw [show (1-r)*a + r*c = b by linarith, show 1-r+r = 1 by ring, one_smul]
  · have hab' : a = b := le_antisymm hab (hac ▸ hbc)
    subst c
    subst b
    exact ⟨1, 0, by simp⟩

private theorem lineAngularAdd (x y : E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hb : AffineMap.lineMap x y b ≠ 0) :
    angularCost (AffineMap.lineMap x y a) (AffineMap.lineMap x y c) =
      angularCost (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) +
      angularCost (AffineMap.lineMap x y b) (AffineMap.lineMap x y c) := by
  unfold angularCost
  rw [lineDistAdd x y hab hbc, lineAngleAdd x y hab hbc hb]
  ring

private theorem angular_var_upper (x y : E) {a b : ℝ}
    (hn : ∀ t ∈ Icc a b, AffineMap.lineMap x y t ≠ 0) :
    varOn (AffineMap.lineMap x y) (Icc a b) ≤
      ENNReal.ofReal (angularCost (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) := by
  let f := AffineMap.lineMap (k := ℝ) x y
  let F := fun t => angularCost (f a) (f t)
  have hnon (p q : E) : 0 ≤ angularCost p q := add_nonneg dist_nonneg (angle_nonneg _ _)
  rw [← sub_zero (angularCost (f a) (f b))]
  apply var_upper f _ F 0 (F b)
  · intro t _
    exact hnon _ _
  · intro t ht
    have he := lineAngularAdd x y ht.1 ht.2 (hn t ht)
    have h := hnon (f t) (f b)
    change F b = F t + angularCost (f t) (f b) at he
    linarith
  · intro u hu v _ huv
    have he := lineAngularAdd x y hu.1 huv (hn u hu)
    change F v = F u + angularCost (f u) (f v) at he
    rw [he, add_sub_cancel_left]
    exact min_le_left _ _

private theorem shortcut_zero_right (x : E) : shortcut x 0 = ‖x‖ := by
  refine le_antisymm ?_ (by simpa only [dist_zero_right] using dist_le_shortcut x 0)
  simpa [radialCost, shortcut] using min_le_right (angularCost x 0) (radialCost x 0)

private theorem shortcut_zero_left (x : E) : shortcut 0 x = ‖x‖ := by
  rw [shortcut_comm, shortcut_zero_right]

private theorem shortcut_smul (x : E) (s t : ℝ) :
    shortcut (s • x) (t • x) = dist (s • x) (t • x) := by
  by_cases hx : x = 0
  · simp [hx, shortcut_self]
  by_cases hs : s = 0
  · simp [hs, shortcut_zero_left]
  by_cases ht : t = 0
  · simp [ht, shortcut_zero_right]
  apply le_antisymm _ (dist_le_shortcut _ _)
  have same (h : 0 < t / s) :
      shortcut (s • x) (t • x) ≤ dist (s • x) (t • x) := by
    have ha : angle (s • x) (t • x) = 0 := by
      refine angle_eq_zero_iff.mpr ⟨smul_ne_zero hs hx, t/s, h, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hs]
    exact (min_le_left _ _).trans_eq (by simp [angularCost, ha])
  rcases lt_or_gt_of_ne hs with hs' | hs' <;> rcases lt_or_gt_of_ne ht with ht' | ht'
  · exact same (div_pos_of_neg_of_neg ht' hs')
  · refine (min_le_right _ _).trans_eq ?_
    simp only [dist_eq_norm, ← sub_smul, radialCost, norm_smul, Real.norm_eq_abs,
      abs_of_neg hs', abs_of_pos ht', abs_of_neg (show s - t < 0 by linarith)]
    ring
  · refine (min_le_right _ _).trans_eq ?_
    simp only [dist_eq_norm, ← sub_smul, radialCost, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs', abs_of_neg ht', abs_of_pos (show 0 < s - t by linarith)]
    ring
  · exact same (div_pos ht' hs')

private theorem euclidean_var_upper (x y : E) {a b : ℝ}
    (hD : ∀ u v : ℝ, shortcut (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) =
      dist (AffineMap.lineMap x y u) (AffineMap.lineMap x y v)) :
    varOn (AffineMap.lineMap x y) (Icc a b) ≤
      ENNReal.ofReal (dist (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) := by
  let f := AffineMap.lineMap (k := ℝ) x y
  let F := fun t => dist (f a) (f t)
  rw [← sub_zero (dist (f a) (f b))]
  apply var_upper f _ F 0 (F b)
  · intros
    exact dist_nonneg
  · intro t ht
    have he := lineDistAdd x y ht.1 ht.2
    change F b = F t + dist (f t) (f b) at he
    linarith [dist_nonneg (x := f t) (y := f b)]
  · intro u hu v _ huv
    have he := lineDistAdd x y hu.1 huv
    change F v = F u + dist (f u) (f v) at he
    rw [hD, he, add_sub_cancel_left]

private theorem radial_line_var (x y : E) {r a b : ℝ}
    (hr : AffineMap.lineMap x y r = 0) (hab : a ≤ b) :
    varOn (AffineMap.lineMap x y) (Icc a b) =
      ENNReal.ofReal (shortcut (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) := by
  have hf (t : ℝ) : AffineMap.lineMap x y t = (t-r) • (y-x) := by
    rw [AffineMap.lineMap_apply_module'] at hr ⊢
    calc
      _ = t • (y-x) + -(r • (y-x)) := by
        exact congrArg (fun v : E => t • (y-x) + v) (eq_neg_of_add_eq_zero_right hr)
      _ = _ := by rw [sub_smul]; exact (sub_eq_add_neg _ _).symm
  have hD (u v : ℝ) : shortcut (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) =
      dist (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) := by
    rw [hf u, hf v, shortcut_smul]
  refine le_antisymm ?_ (var_lower _ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  rw [hD]
  exact euclidean_var_upper x y hD

private theorem angular_lt_radial_nhds (x : E) (hx : x ≠ 0) :
    {z : E × E | angularCost z.1 z.2 < radialCost z.1 z.2} ∈ 𝓝 (x,x) := by
  have hradial : Continuous (fun z : E × E => radialCost z.1 z.2) :=
    continuous_fst.norm.add continuous_snd.norm
  have hlt : angularCost x x < radialCost x x := by
    rw [angularCost, dist_self, angle_self hx, add_zero, radialCost]
    exact add_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx)
  exact (angularCost_continuousAt hx).eventually_lt hradial.continuousAt hlt

private theorem prod_nhds_ball {A : Type*} [PseudoMetricSpace A] {x : A}
    {s : Set (A × A)} (hs : s ∈ 𝓝 (x,x)) :
    ∃ δ > 0, ∀ a b : A, dist a x < δ → dist b x < δ → (a,b) ∈ s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, hδ, fun a b ha hb => hball ?_⟩
  change max (dist a x) (dist b x) < δ
  exact max_lt_iff.mpr ⟨ha,hb⟩

private theorem angular_branch_at (x : E) (hx : x ≠ 0) :
    ∃ δ > 0, ∀ a b : E, dist a x < δ → dist b x < δ →
      shortcut a b = angularCost a b := by
  obtain ⟨δ, hδ, h⟩ := prod_nhds_ball (angular_lt_radial_nhds x hx)
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  have hc : angularCost a b < radialCost a b := h a b ha hb
  exact min_eq_left hc.le

private theorem angular_branch_near (f : ℝ → E) (hf : Continuous f)
    (t : ℝ) (ht : f t ≠ 0) :
    ∃ ε > 0, ∀ a b : ℝ, t - ε < a → a ≤ b → b < t + ε →
      shortcut (f a) (f b) = angularCost (f a) (f b) := by
  obtain ⟨δ, hδ, hbranch⟩ := angular_branch_at (f t) ht
  obtain ⟨ε, hε, hfε⟩ := Metric.continuousAt_iff.mp hf.continuousAt δ hδ
  refine ⟨ε, hε, ?_⟩
  intro a b ha hab hb
  have had : dist a t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [ha, hab, hb]
  have hbd : dist b t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [ha, hab, hb]
  exact hbranch (f a) (f b) (hfε had) (hfε hbd)

private theorem shortcut_line_variation (x y : E) (t : ℝ) :
    ∃ ε > 0, ∀ a b : ℝ, t - ε < a → a ≤ b → b < t + ε →
      varOn (AffineMap.lineMap x y) (Icc a b) =
        ENNReal.ofReal (shortcut (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) := by
  by_cases h : ∃ r : ℝ, AffineMap.lineMap x y r = 0
  · obtain ⟨r, hr⟩ := h
    exact ⟨1, zero_lt_one, fun a b _ hab _ => radial_line_var x y hr hab⟩
  let f : ℝ → E := AffineMap.lineMap x y
  have hf : Continuous f := (lipschitzWith_lineMap x y).continuous
  have hn (u : ℝ) : f u ≠ 0 := fun hu => h ⟨u, hu⟩
  obtain ⟨ε, hε, hm⟩ := angular_branch_near f hf t (hn t)
  refine ⟨ε, hε, ?_⟩
  intro a b ha hab hb
  change varOn f (Icc a b) = ENNReal.ofReal (shortcut (f a) (f b))
  refine le_antisymm ?_ (var_lower f ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  rw [hm a b ha hab hb]
  exact angular_var_upper x y (fun u _ => hn u)

private theorem shortcut_locallyMinimizing (x y : E) :
    @OMA.S_mo_229041.LocallyMinimizing E counterMetric (AffineMap.lineMap x y) := by
  intro t
  obtain ⟨ε, hε, hv⟩ := shortcut_line_variation x y t
  exact ⟨ε, hε, fun a b ha hab hb => (hv a b ha hab hb).trans (counter_edist _ _).symm⟩

private abbrev counterPath (x y : E) :=
  @Path E counterMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace x y

private theorem pathVariation (f : ℝ → E) (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : counterPath (f a) (f b), varOn (fun t => γ t) univ ≤ varOn f (Icc a b) := by
  let φ : unitInterval → ℝ := fun t => AffineMap.lineMap a b (t : ℝ)
  have hφ : Continuous φ := (lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val
  have hmono : Monotone φ := by
    intro u v huv
    change AffineMap.lineMap a b (u : ℝ) ≤ AffineMap.lineMap a b (v : ℝ)
    simp only [AffineMap.lineMap_apply_ring']
    have huv' : (u : ℝ) ≤ (v : ℝ) := huv
    exact add_le_add_left (mul_le_mul_of_nonneg_right huv' (sub_nonneg.mpr hab)) a
  have hmap : MapsTo φ (univ : Set unitInterval) (Icc a b) := by
    intro t _
    have h₀ : (0 : unitInterval) ≤ t := t.2.1
    have h₁ : t ≤ (1 : unitInterval) := t.2.2
    exact ⟨by simpa [φ] using hmono h₀, by simpa [φ] using hmono h₁⟩
  let γ : counterPath (f a) (f b) :=
    ⟨⟨f ∘ φ, hf.comp hφ⟩, by simp [φ], by simp [φ]⟩
  refine ⟨γ, ?_⟩
  exact @eVariationOn.comp_le_of_monotoneOn ℝ _ E
    counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace unitInterval _
    f (Icc a b) univ φ (hmono.monotoneOn univ) hmap

private theorem origin_path (x y : E) :
    ∃ γ : counterPath x y, varOn (fun t => γ t) univ ≤ ENNReal.ofReal (radialCost x y) := by
  let f : ℝ → E := fun t => max (-t) 0 • x + max t 0 • y
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hleft : EqOn f (AffineMap.lineMap (0 : E) (-x)) (Icc (-1 : ℝ) 0) := by
    intro t ht
    have ht' := ht.2
    simp only [f, max_eq_left (neg_nonneg.mpr ht'), max_eq_right ht', zero_smul, add_zero,
      AffineMap.lineMap_apply_module]
    module
  have hright : EqOn f (AffineMap.lineMap (0 : E) y) (Icc (0 : ℝ) 1) := by
    intro t ht
    have ht' := ht.1
    simp [f, max_eq_right (neg_nonpos.mpr ht'), max_eq_left ht', AffineMap.lineMap_apply_module]
  have ha : f (-1) = x := by norm_num [f]
  have hb : f 1 = y := by norm_num [f]
  obtain ⟨γ, hγ⟩ := pathVariation f hf (show (-1 : ℝ) ≤ 1 by norm_num)
  refine ⟨γ.cast ha.symm hb.symm, ?_⟩
  simp only [Path.cast_coe]
  apply hγ.trans
  have he := @eVariationOn.Icc_add_Icc ℝ _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    f univ (-1) 0 1 (by norm_num) zero_le_one (mem_univ _)
  simp only [univ_inter] at he
  change varOn f (Icc (-1 : ℝ) 0) + varOn f (Icc (0 : ℝ) 1) =
    varOn f (Icc (-1 : ℝ) 1) at he
  rw [← he]
  have heL := @eVariationOn.eq_of_eqOn ℝ _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    f (AffineMap.lineMap 0 (-x)) _ hleft
  have heR := @eVariationOn.eq_of_eqOn ℝ _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    f (AffineMap.lineMap 0 y) _ hright
  change varOn f (Icc (-1 : ℝ) 0) = varOn (AffineMap.lineMap 0 (-x)) (Icc (-1 : ℝ) 0) at heL
  change varOn f (Icc (0 : ℝ) 1) = varOn (AffineMap.lineMap 0 y) (Icc (0 : ℝ) 1) at heR
  rw [heL, heR]
  have hvL := radial_line_var 0 (-x) (r := 0) (a := -1) (b := 0) (by simp) (by norm_num)
  have hvR := radial_line_var 0 y (r := 0) (a := 0) (b := 1) (by simp) zero_le_one
  rw [hvL, hvR]
  simp [AffineMap.lineMap_apply_module, shortcut_zero_left, shortcut_zero_right, radialCost,
    ENNReal.ofReal_add (norm_nonneg x) (norm_nonneg y)]

private theorem shortcut_length : @OMA.S_mo_229041.IsLengthSpace E counterMetric := by
  intro x y
  rw [counter_edist]
  change ENNReal.ofReal (shortcut x y) = ⨅ γ : counterPath x y, varOn (fun t => γ t) univ
  apply le_antisymm
  · refine le_iInf fun γ => ?_
    have h := var_lower (fun t : unitInterval => γ t) (mem_univ (0 : unitInterval))
      (mem_univ (1 : unitInterval))
    simpa only [γ.source, γ.target] using h
  · rcases le_or_gt (radialCost x y) (angularCost x y) with hr | hr
    · rw [show shortcut x y = radialCost x y from min_eq_right hr]
      obtain ⟨γ, hγ⟩ := origin_path x y
      exact (iInf_le _ γ).trans hγ
    · rw [show shortcut x y = angularCost x y from min_eq_left hr.le]
      let f : ℝ → E := AffineMap.lineMap x y
      have hf : Continuous f := (lipschitzWith_lineMap x y).continuous
      have hno (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
        intro hz
        have hh := lineDistAdd x y ht.1 ht.2
        change dist (f 0) (f 1) = dist (f 0) (f t) + dist (f t) (f 1) at hh
        rw [hz] at hh
        have he : dist x y = radialCost x y := by simpa [f, radialCost] using hh
        have h := angle_nonneg x y
        unfold angularCost at hr
        linarith
      obtain ⟨γ, hγ⟩ := pathVariation f hf zero_le_one
      have hv := angular_var_upper x y hno
      let γ' : counterPath x y := γ.cast (by simp [f]) (by simp [f])
      refine (iInf_le (fun p : counterPath x y => varOn (fun t => p t) univ) γ').trans ?_
      simpa only [γ', Path.cast_coe, f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        using hγ.trans hv

private theorem shortcut_fails :
    ∃ x y : E, ENNReal.ofReal (shortcut x y) < varOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) := by
  let w : E := EuclideanSpace.single (0 : Fin 2) 1
  let z : E := EuclideanSpace.single (1 : Fin 2) 1
  let m : E := AffineMap.lineMap w z (1/2 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w]
  have hz : ‖z‖ = 1 := by simp [z]
  have hm₀ : m 0 = 1/2 := by norm_num [m, w, z, AffineMap.lineMap_apply_module, PiLp.single_apply]
  have hm₁ : m 1 = 1/2 := by norm_num [m, w, z, AffineMap.lineMap_apply_module, PiLp.single_apply]
  have hm : m ≠ 0 := by
    intro h
    rw [h] at hm₀
    norm_num at hm₀
  have hangleL : 0 < angle w m := by
    refine lt_of_le_of_ne (angle_nonneg _ _) (Ne.symm ?_)
    intro h
    obtain ⟨_, c, _, hc⟩ := angle_eq_zero_iff.mp h
    rw [hc] at hm₁
    norm_num [w, PiLp.single_apply] at hm₁
  have hangleR : 0 < angle m z := by
    rw [angle_comm]
    refine lt_of_le_of_ne (angle_nonneg _ _) (Ne.symm ?_)
    intro h
    obtain ⟨_, c, _, hc⟩ := angle_eq_zero_iff.mp h
    rw [hc] at hm₀
    norm_num [z, PiLp.single_apply] at hm₀
  let r := min (angle w m) (angle m z) / 2
  have hr : 0 < r := half_pos (lt_min hangleL hangleR)
  have hrL : r < angle w m := by
    have h := min_le_left (angle w m) (angle m z)
    dsimp [r]
    linarith
  have hrR : r < angle m z := by
    have h := min_le_right (angle w m) (angle m z)
    dsimp [r]
    linarith
  let x := r • w
  let y := r • z
  let q := r • m
  have hq : AffineMap.lineMap x y (1/2 : ℝ) = q := by
    simp only [x, y, q, m, AffineMap.lineMap_apply_module]
    module
  have hnx : ‖x‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw]
  have hny : ‖y‖ = r := by simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz]
  have hnq : 0 < ‖q‖ := norm_pos_iff.mpr (smul_ne_zero hr.ne' hm)
  have hl : r < shortcut x q := by
    apply lt_min
    · unfold angularCost
      rw [show angle x q = angle w m from angle_smul_smul hr.ne' w m]
      linarith [dist_nonneg (x := x) (y := q)]
    · simp only [radialCost, hnx]
      linarith
  have hr' : r < shortcut q y := by
    apply lt_min
    · unfold angularCost
      rw [show angle q y = angle m z from angle_smul_smul hr.ne' m z]
      linarith [dist_nonneg (x := q) (y := y)]
    · simp only [radialCost, hny]
      linarith
  refine ⟨x, y, ?_⟩
  let p : ℕ → ℝ := fun i => min (i : ℝ) 2 / 2
  have hp : Monotone p := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (min_le_min_right _ hij') (by norm_num)
  have hpm (i : ℕ) : p i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (le_min (Nat.cast_nonneg _) (by norm_num)) (by norm_num)
    · exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using min_le_right (i : ℝ) 2)
  have h₀ : p 0 = 0 := by norm_num [p]
  have h₁ : p 1 = 1/2 := by norm_num [p, min_def]
  have h₂ : p 2 = 1 := by norm_num [p]
  have hv := @eVariationOn.sum_le ℝ _ E counterMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    (AffineMap.lineMap x y) (Icc 0 1) 2 p hp hpm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hv
  change @edist E counterMetric.toPseudoMetricSpace.toEDist
      (AffineMap.lineMap x y (p 1)) (AffineMap.lineMap x y (p 0)) +
    @edist E counterMetric.toPseudoMetricSpace.toEDist
      (AffineMap.lineMap x y (p 2)) (AffineMap.lineMap x y (p 1)) ≤
    varOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) at hv
  rw [h₀, h₁, h₂, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hq,
    counter_edist, counter_edist] at hv
  have hs : shortcut x y < shortcut q x + shortcut y q := by
    have hd : shortcut x y ≤ radialCost x y := min_le_right _ _
    rw [radialCost, hnx, hny] at hd
    rw [shortcut_comm q x, shortcut_comm y q]
    linarith
  refine lt_of_lt_of_le ?_ hv
  rw [← ENNReal.ofReal_add (shortcut_nonneg q x) (shortcut_nonneg y q)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (shortcut_nonneg x y)).mpr hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229041.main) := by
  intro h
  obtain ⟨x, y, hxy⟩ := shortcut_fails
  exact hxy.ne (h 2 counterMetric rfl shortcut_length (fun a b _ => shortcut_locallyMinimizing a b) x y)
