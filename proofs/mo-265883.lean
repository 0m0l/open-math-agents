import OMAStatements.S_mo_265883

open Set Function Filter Topology
open scoped NNReal

namespace OMA.X_mo_265883

abbrev I := unitInterval

noncomputable def trough (h : C(I, ℝ)) (s t : I) : ℝ := sInf (h '' uIcc s t)

theorem trough_attained (h : C(I, ℝ)) (s t : I) :
    ∃ u ∈ uIcc s t, h u = trough h s t := by
  obtain ⟨u, hu, hmin⟩ := isCompact_uIcc.exists_isMinOn
    (s := uIcc s t) ⟨s, left_mem_uIcc⟩ h.continuous.continuousOn
  refine ⟨u, hu, ?_⟩
  exact (IsLeast.csInf_eq ⟨mem_image_of_mem h hu, by
    rintro _ ⟨v, hv, rfl⟩
    exact hmin hv⟩).symm

theorem trough_le (h : C(I, ℝ)) {s t u : I} (hu : u ∈ uIcc s t) :
    trough h s t ≤ h u :=
  csInf_le (isCompact_uIcc.image h.continuous).bddBelow (mem_image_of_mem h hu)

theorem le_trough (h : C(I, ℝ)) {s t : I} {a : ℝ}
    (ha : ∀ u ∈ uIcc s t, a ≤ h u) : a ≤ trough h s t := by
  obtain ⟨u, hu, hmin⟩ := trough_attained h s t
  exact hmin ▸ ha u hu

theorem trough_comm (h : C(I, ℝ)) (s t : I) :
    trough h s t = trough h t s := by
  unfold trough
  rw [uIcc_comm]

@[simp] theorem trough_self (h : C(I, ℝ)) (s : I) :
    trough h s s = h s := by simp [trough]

theorem trough_triangle (h : C(I, ℝ)) (s t u : I) :
    min (trough h s t) (trough h t u) ≤ trough h s u := by
  apply le_trough
  intro v hv
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv | hv
  · exact (min_le_left _ _).trans (trough_le h hv)
  · exact (min_le_right _ _).trans (trough_le h hv)

structure Below (h : C(I, ℝ)) where
  time : I
  level : ℝ
  nonnegative : 0 ≤ level
  below : level ≤ h time

variable {h : C(I, ℝ)}

theorem below_eq (p q : Below h) (ht : p.time = q.time) (hl : p.level = q.level) : p = q := by
  cases p
  cases q
  simp_all

noncomputable def common (p q : Below h) : ℝ :=
  min (min p.level q.level) (trough h p.time q.time)

theorem common_left (p q : Below h) : common p q ≤ p.level :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem common_right (p q : Below h) : common p q ≤ q.level :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem common_comm (p q : Below h) : common p q = common q p := by
  simp only [common, trough_comm h p.time q.time, min_comm p.level q.level]

@[simp] theorem common_self (p : Below h) : common p p = p.level := by
  simp [common, min_eq_left p.below]

theorem common_triangle (p q r : Below h) :
    min (common p q) (common q r) ≤ common p r := by
  apply le_min
  · exact le_min ((min_le_left _ _).trans (common_left _ _))
      ((min_le_right _ _).trans (common_right _ _))
  · apply le_trans _ (trough_triangle h p.time q.time r.time)
    exact le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))

noncomputable def treeDist (p q : Below h) : ℝ :=
  p.level + q.level - 2 * common p q

theorem treeDist_eq (p q : Below h) : treeDist p q = p.level + q.level - 2 * common p q := rfl

noncomputable instance belowPseudoMetric (h : C(I, ℝ)) : PseudoMetricSpace (Below h) where
  dist := treeDist
  dist_self p := by simp [treeDist]; ring
  dist_comm p q := by simp [treeDist, common_comm p q, add_comm p.level q.level]
  dist_triangle p q r := by
    have hc := common_triangle p q r
    have h₁ := common_right p q
    have h₂ := common_left q r
    simp only [treeDist]
    rcases min_choice (common p q) (common q r) with he | he <;>
      rw [he] at hc <;> linarith

abbrev Tree (h : C(I, ℝ)) := SeparationQuotient (Below h)

noncomputable def point (p : Below h) : Tree h := SeparationQuotient.mk p

theorem point_surjective (h : C(I, ℝ)) : Surjective (point (h := h)) :=
  SeparationQuotient.surjective_mk

theorem dist_point (p q : Below h) : dist (point p) (point q) = treeDist p q :=
  SeparationQuotient.dist_mk p q

def atHeight (p : Below h) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ p.level) : Below h :=
  ⟨p.time, a, ha, ha'.trans p.below⟩

noncomputable def top (hn : ∀ t, 0 ≤ h t) (t : I) : Tree h :=
  point ⟨t, h t, hn t, le_rfl⟩

theorem dist_top (hn : ∀ t, 0 ≤ h t) (s t : I) :
    dist (top hn s) (top hn t) = h s + h t - 2 * trough h s t := by
  exact congrArg (fun m : ℝ => h s + h t - 2 * m) <|
    min_eq_right (le_min (trough_le h left_mem_uIcc) (trough_le h right_mem_uIcc))

theorem top_continuous (hn : ∀ t, 0 ≤ h t) : Continuous (top hn) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.continuous_iff.mp h.continuous t (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨u, hu, hmin⟩ := trough_attained h s t
  have hdu : dist u t ≤ dist s t := by
    change dist (u : ℝ) (t : ℝ) ≤ dist (s : ℝ) (t : ℝ)
    simp only [Real.dist_eq]
    have hu' : (u : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) := by
      change min (s : ℝ) (t : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ max (s : ℝ) (t : ℝ)
      exact hu
    exact abs_sub_le_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_comm (s : ℝ) t ▸ hu'))
  have hsn := hsmall s hs
  have hun := hsmall u (hdu.trans_lt hs)
  rw [dist_top, ← hmin]
  rw [Real.dist_eq, abs_lt] at hsn hun
  linarith [hsn.2, hun.1]

theorem top_surjective (hn : ∀ t, 0 ≤ h t) (hzero : h 0 = 0) : Surjective (top hn) := by
  intro q
  obtain ⟨p, rfl⟩ := point_surjective h q
  let S : Set I := Icc 0 p.time ∩ h ⁻¹' {p.level}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_singleton.preimage h.continuous)
  have h0t : (0 : I) ≤ p.time := p.time.property.1
  have hS' : S.Nonempty := by
    have hlev : p.level ∈ Icc (h 0) (h p.time) := ⟨hzero ▸ p.nonnegative, p.below⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc h0t h.continuous.continuousOn hlev
    exact ⟨v, hv, hv'⟩
  obtain ⟨s, hs, hsmax⟩ := hS.exists_isMaxOn hS' continuous_id.continuousOn
  have hsval : h s = p.level := hs.2
  have hst : s ≤ p.time := hs.1.2
  have htrough : p.level ≤ trough h s p.time := by
    apply le_trough
    intro u hu
    rw [uIcc_of_le hst] at hu
    by_contra! hlt
    have hlev : p.level ∈ Icc (h u) (h p.time) := ⟨hlt.le, p.below⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hu.2 h.continuous.continuousOn hlev
    have hvgt : u < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact (ne_of_lt hlt) hv')
    exact (not_lt_of_ge (hsmax (show v ∈ S from ⟨⟨(show (0 : I) ≤ u from u.property.1).trans hv.1, hv.2⟩, hv'⟩)))
      (hu.1.trans_lt hvgt)
  refine ⟨s, ?_⟩
  apply dist_eq_zero.mp
  rw [top, dist_point]
  simp [treeDist, common, hsval, min_eq_left htrough] <;> ring

theorem tree_compact (hn : ∀ t, 0 ≤ h t) (hzero : h 0 = 0) :
    CompactSpace (Tree h) :=
  ⟨(range_eq_univ.mpr (top_surjective hn hzero)) ▸
      isCompact_range (top_continuous hn)⟩

theorem common_nonnegative (hn : ∀ t, 0 ≤ h t) (p q : Below h) :
    0 ≤ common p q :=
  le_min (le_min p.nonnegative q.nonnegative) (le_trough h (fun t _ => hn t))

noncomputable def root (hn : ∀ t, 0 ≤ h t) : Tree h :=
  point ⟨0, 0, le_rfl, hn 0⟩

theorem dist_root (hn : ∀ t, 0 ≤ h t) (p : Below h) :
    dist (root hn) (point p) = p.level := by
  change treeDist ⟨0, 0, le_rfl, hn 0⟩ p = _
  unfold treeDist common
  rw [min_eq_left p.nonnegative, min_eq_left (le_trough h (fun t _ => hn t))]
  ring

noncomputable def altitude (hn : ∀ t, 0 ≤ h t) (p : Tree h) : ℝ :=
  dist (root hn) p

noncomputable def fork (hn : ∀ t, 0 ≤ h t) (p q : Tree h) : ℝ :=
  (altitude hn p + altitude hn q - dist p q) / 2

theorem fork_point (hn : ∀ t, 0 ≤ h t) (p q : Below h) :
    fork hn (point p) (point q) = common p q := by
  simp only [fork, altitude, dist_root, dist_point, treeDist]
  ring

theorem continuous_fork (hn : ∀ t, 0 ≤ h t) (p : Tree h) :
    Continuous (fork hn p) := by unfold fork altitude; fun_prop

theorem fork_comm (hn : ∀ t, 0 ≤ h t) (x y : Tree h) :
    fork hn x y = fork hn y x := by
  simp only [fork, dist_comm x y, add_comm (altitude hn x) (altitude hn y)]

theorem fork_le_right (hn : ∀ t, 0 ≤ h t) (x y : Tree h) :
    fork hn x y ≤ altitude hn y := by
  obtain ⟨p, rfl⟩ := point_surjective h x
  obtain ⟨q, rfl⟩ := point_surjective h y
  simp only [fork_point, altitude, dist_root]
  exact common_right p q

theorem fork_triangle (hn : ∀ t, 0 ≤ h t) (x y z : Tree h) :
    min (fork hn x y) (fork hn y z) ≤ fork hn x z := by
  obtain ⟨p, rfl⟩ := point_surjective h x
  obtain ⟨q, rfl⟩ := point_surjective h y
  obtain ⟨r, rfl⟩ := point_surjective h z
  simpa only [fork_point] using common_triangle p q r

theorem same_ancestor (p : Below h) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hpa : a ≤ p.level) (hpb : b ≤ p.level) :
    treeDist (atHeight p a ha hpa) (atHeight p b hb hpb) = |a - b| := by
  change a + b - 2 * min (min a b) (trough h p.time p.time) = _
  rw [trough_self, min_eq_left ((min_le_left a b).trans (hpa.trans p.below))]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

theorem branch_common (p q : Below h) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hpa : a ≤ p.level) (hpb : b ≤ q.level)
    (hma : common p q ≤ a) (hmb : common p q ≤ b) :
    common (atHeight p a ha hpa) (atHeight q b hb hpb) = common p q := by
  change min (min a b) (trough h p.time q.time) = common p q
  apply le_antisymm
  · exact le_min (le_min
      ((min_le_left _ _).trans ((min_le_left _ _).trans hpa))
      ((min_le_left _ _).trans ((min_le_right _ _).trans hpb))) (min_le_right _ _)
  · exact le_min (le_min hma hmb) (min_le_right _ _)

noncomputable def segmentPoint (hn : ∀ t, 0 ≤ h t) (p q : Below h) (t : I) : Below h := by
  let m := common p q
  let l := (t : ℝ) * treeDist p q
  have hm := common_nonnegative hn p q
  have hp := common_left p q
  have hq := common_right p q
  have hl0 : 0 ≤ l := mul_nonneg t.property.1 (dist_nonneg (x := p) (y := q))
  have hl1 : l ≤ treeDist p q :=
    mul_le_of_le_one_left (dist_nonneg (x := p) (y := q)) t.property.2
  exact if hl : l ≤ p.level - m then
    atHeight p (p.level - l) (by dsimp [m] at hl; linarith) (by linarith)
  else
    atHeight q (l - p.level + 2 * m)
      (by dsimp [m] at hl ⊢; linarith)
      (by dsimp [m] at ⊢; unfold treeDist at hl1; linarith)

theorem segmentPoint_dist (hn : ∀ t, 0 ≤ h t) (p q : Below h) (s t : I) :
    treeDist (segmentPoint hn p q s) (segmentPoint hn p q t) =
      treeDist p q * dist s t := by
  have hD : 0 ≤ treeDist p q := dist_nonneg (x := p) (y := q)
  change _ = treeDist p q * |(s : ℝ) - (t : ℝ)|
  rw [← abs_of_nonneg hD, ← abs_mul, mul_sub]
  simp only [segmentPoint]
  split_ifs with hs ht
  · rw [same_ancestor, ← abs_neg]
    congr 1
    ring
  · have hca : common p q ≤ p.level - (s : ℝ) * treeDist p q := by linarith
    have hcb : common p q ≤ (t : ℝ) * treeDist p q - p.level + 2 * common p q := by linarith
    rw [treeDist_eq, branch_common _ _ _ _ _ _ _ _ hca hcb]
    change p.level - (s : ℝ) * treeDist p q +
      ((t : ℝ) * treeDist p q - p.level + 2 * common p q) - 2 * common p q = _
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hca : common p q ≤ p.level - (t : ℝ) * treeDist p q := by linarith
    have hcb : common p q ≤ (s : ℝ) * treeDist p q - p.level + 2 * common p q := by linarith
    rw [treeDist_eq]
    conv_lhs =>
      enter [2, 2]
      rw [common_comm, branch_common _ _ _ _ _ _ _ _ hca hcb]
    change (s : ℝ) * treeDist p q - p.level + 2 * common p q +
      (p.level - (t : ℝ) * treeDist p q) - 2 * common p q = _
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [same_ancestor]
    congr 1
    ring

noncomputable def segment (hn : ∀ t, 0 ≤ h t) (p q : Below h) (t : I) : Tree h :=
  point (segmentPoint hn p q t)

theorem segment_dist (hn : ∀ t, 0 ≤ h t) (p q : Below h) (s t : I) :
    dist (segment hn p q s) (segment hn p q t) = treeDist p q * dist s t := by
  rw [segment, segment, dist_point, segmentPoint_dist]

theorem zero_coe : ((0 : I) : ℝ) = 0 := rfl

theorem one_coe : ((1 : I) : ℝ) = 1 := rfl

theorem segment_zero (hn : ∀ t, 0 ≤ h t) (p q : Below h) :
    segment hn p q 0 = point p := by
  have hm := common_left p q
  apply dist_eq_zero.mp
  rw [segment, dist_point]
  unfold segmentPoint
  simp only [zero_coe, zero_mul]
  rw [dif_pos (sub_nonneg.mpr hm)]
  change p.level - 0 + p.level - 2 * min (min (p.level - 0) p.level)
    (trough h p.time p.time) = 0
  simp [min_eq_left p.below] <;> ring

theorem segment_one (hn : ∀ t, 0 ≤ h t) (p q : Below h) :
    segment hn p q 1 = point q := by
  have hq := common_right p q
  apply dist_eq_zero.mp
  rw [segment, dist_point]
  unfold segmentPoint
  simp only [one_coe, one_mul]
  split_ifs with hl
  · have hm : q.level = common p q := by unfold treeDist at hl; linarith
    have hpl : p.level - treeDist p q = q.level := by unfold treeDist; linarith
    have hb : common p q ≤ p.level - treeDist p q := by linarith
    have hcommon : common (segmentPoint hn p q 1) q = common p q := by
      unfold segmentPoint
      simp only [one_coe, one_mul, dif_pos hl]
      simpa only [atHeight] using
        (branch_common p q (p.level - treeDist p q) q.level
          (by rw [hpl]; exact q.nonnegative)
          q.nonnegative (sub_le_self _ (dist_nonneg (x := p) (y := q)))
          le_rfl hb hq)
    unfold segmentPoint at hcommon
    simp only [one_coe, one_mul, dif_pos hl] at hcommon
    rw [treeDist_eq, hcommon]
    change p.level - treeDist p q + q.level - 2 * common p q = 0
    linarith
  · have hv : treeDist p q - p.level + 2 * common p q = q.level := by unfold treeDist; ring
    change (treeDist p q - p.level + 2 * common p q) + q.level -
      2 * min (min (treeDist p q - p.level + 2 * common p q) q.level)
          (trough h q.time q.time) = 0
    rw [hv, min_self, trough_self, min_eq_left q.below]
    ring

theorem segment_continuous (hn : ∀ t, 0 ≤ h t) (p q : Below h) :
    Continuous (segment hn p q) := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨treeDist p q,
    dist_nonneg (x := p) (y := q)⟩) (fun s t => (segment_dist hn p q s t).le)).continuous

theorem tree_locallyPathConnected (hn : ∀ t, 0 ≤ h t) : LocallyPathConnectedSpace (Tree h) := by
  apply LocallyPathConnectedSpace.of_bases (fun x => Metric.nhds_basis_ball)
  intro x r hr
  obtain ⟨p, rfl⟩ := point_surjective h x
  refine ⟨point p, Metric.mem_ball_self hr, ?_⟩
  intro y hy
  obtain ⟨q, rfl⟩ := point_surjective h y
  refine ⟨⟨⟨segment hn p q, segment_continuous hn p q⟩, segment_zero hn p q,
    segment_one hn p q⟩, ?_⟩
  intro t
  change dist (segment hn p q t) (point p) < r
  rw [← segment_zero hn p q, segment_dist]
  apply lt_of_le_of_lt _ (show treeDist p q < r from
    (dist_point p q) ▸ (dist_comm (point p) (point q)) ▸ hy)
  apply mul_le_of_le_one_right (dist_nonneg (x := p) (y := q))
  change dist (t : ℝ) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
  exact t.property.2

@[simp] theorem fork_self (hn : ∀ t, 0 ≤ h t) (x : Tree h) :
    fork hn x x = altitude hn x := by simp only [fork, dist_self]; ring

theorem force_through (hn : ∀ t, 0 ≤ h t) {x y z : Tree h}
    (hxz : fork hn x z = altitude hn z)
    (hxy : fork hn x y ≤ altitude hn z) (hx : altitude hn z < altitude hn x)
    (e : I → Tree h) (he : Continuous e) (he0 : e 0 = x) (he1 : e 1 = y) :
    z ∈ range e := by
  classical
  by_contra hnot
  let c := altitude hn z
  let U : Set (Tree h) := {w | c < fork hn x w}
  let V : Set (Tree h) := {w | fork hn x w < c} ∪
    ⋃ a : {a : Tree h // fork hn x a = c}, {w | c < fork hn a w}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_fork hn x)
  have hV : IsOpen V := (isOpen_lt (continuous_fork hn x) continuous_const).union
    (isOpen_iUnion fun a => isOpen_lt continuous_const (continuous_fork hn a))
  have hdisj : Disjoint U V := by
    refine disjoint_left.2 ?_
    intro w hw hw'
    change c < fork hn x w at hw
    rcases hw' with hlt | hbranch
    · exact (not_lt_of_ge hw.le) hlt
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hbranch
      change c < fork hn a w at ha
      have hle := fork_triangle hn x w a
      rw [a.property, fork_comm hn w a] at hle
      exact (not_lt_of_ge hle) (lt_min hw ha)
  have hcover : range e ⊆ U ∪ V := by
    intro w hw
    rcases lt_trichotomy (fork hn x w) c with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · have hcw : c ≤ altitude hn w := heq ▸ fork_le_right hn x w
      rcases hcw.eq_or_lt with halt | halt
      · have hle := fork_triangle hn w x z
        rw [fork_comm hn w x, heq, hxz, min_self] at hle
        have hzero : dist w z = 0 := by
          unfold fork at hle
          dsimp [c] at halt hle
          linarith [dist_nonneg (x := w) (y := z)]
        exact (hnot (dist_eq_zero.mp hzero ▸ hw)).elim
      · refine Or.inr (Or.inr (mem_iUnion.2 ⟨⟨w, heq⟩, ?_⟩))
        change c < fork hn w w
        simpa only [fork_self] using halt
    · exact Or.inl hgt
  have hxU : x ∈ U := by
    change c < fork hn x x
    simpa only [fork_self] using hx
  have hxR : x ∈ range e := ⟨0, he0⟩
  have hyR : y ∈ range e := ⟨1, he1⟩
  rcases (isPreconnected_range he).subset_or_subset hU hV hdisj hcover with hsub | hsub
  · exact (not_lt_of_ge hxy) (hsub hyR)
  · exact disjoint_left.1 hdisj hxU (hsub hxR)

theorem segment_range_subset (hn : ∀ t, 0 ≤ h t) (p q : Below h)
    (e : I → Tree h) (he : Continuous e) (he0 : e 0 = point p) (he1 : e 1 = point q) :
    range (segment hn p q) ⊆ range e := by
  rintro _ ⟨t, rfl⟩
  by_cases hstart : segment hn p q t = point p
  · exact ⟨0, he0.trans hstart.symm⟩
  by_cases hfinish : segment hn p q t = point q
  · exact ⟨1, he1.trans hfinish.symm⟩
  have hbranch : ∀ (p q : Below h) (a : ℝ) (ha : 0 ≤ a) (hpa : a ≤ p.level)
      (hle : common p q ≤ a) (hlt : a < p.level)
      (e : I → Tree h) (he : Continuous e)
      (he0 : e 0 = point p) (he1 : e 1 = point q),
      point (atHeight p a ha hpa) ∈ range e := by
    intro p q a ha hpa hle hlt e he he0 he1
    apply force_through hn (x := point p) (y := point q) (z := point (atHeight p a ha hpa))
      _ _ _ e he he0 he1
    · simp only [fork_point, altitude, dist_root]
      change min (min p.level a) (trough h p.time p.time) = a
      rw [min_eq_right hpa, trough_self, min_eq_left (hpa.trans p.below)]
    · simpa only [fork_point, altitude, dist_root, atHeight] using hle
    · simpa only [altitude, dist_root, atHeight] using hlt
  unfold segment at *
  simp only [segmentPoint] at hstart hfinish ⊢
  split_ifs at hstart hfinish ⊢ with ht
  · apply hbranch p q _ _ _ _ _ e he he0 he1
    · linarith
    · refine lt_of_le_of_ne (sub_le_self _ (mul_nonneg t.property.1
        (dist_nonneg (x := p) (y := q)))) ?_
      intro hlevel
      apply hstart
      apply congrArg point
      exact below_eq _ _ rfl hlevel
  · let re : I → I := unitInterval.symm
    have hr : Continuous re := unitInterval.continuous_symm
    have hend₀ : (e ∘ re) 0 = point q := by simpa [re] using he1
    have hend₁ : (e ∘ re) 1 = point p := by simpa [re] using he0
    refine (range_comp_subset_range re e) ?_
    apply hbranch q p _ _ _ _ _ (e ∘ re) (he.comp hr) hend₀ hend₁
    · rw [← common_comm p q]
      linarith
    · have hl : (t : ℝ) * treeDist p q ≤ treeDist p q :=
        mul_le_of_le_one_left (dist_nonneg (x := p) (y := q)) t.property.2
      have hle : (t : ℝ) * treeDist p q - p.level + 2 * common p q ≤ q.level := by
        unfold treeDist at hl ⊢
        linarith
      refine lt_of_le_of_ne hle ?_
      intro hlevel
      apply hfinish
      apply congrArg point
      exact below_eq _ _ rfl hlevel

theorem uniquelyArcwiseConnected (hn : ∀ t, 0 ≤ h t) :
    OMA.S_mo_265883.UniquelyArcwiseConnected (Tree h) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := point_surjective h x
  obtain ⟨q, rfl⟩ := point_surjective h y
  have hD : 0 < treeDist p q := dist_point p q ▸ dist_pos.mpr hxy
  have hc := segment_continuous hn p q
  have hinj : Injective (segment hn p q) := by
    intro s t heq
    have hz := segment_dist hn p q s t
    rw [heq, dist_self, eq_comm, mul_eq_zero] at hz
    exact dist_eq_zero.mp (hz.resolve_left hD.ne')
  refine ⟨range (segment hn p q), ⟨segment hn p q, (hc.isClosedEmbedding hinj).isEmbedding,
    segment_zero hn p q, segment_one hn p q, rfl⟩, ?_⟩
  rintro _ ⟨e, he, he0, he1, rfl⟩
  have hsub := segment_range_subset hn p q e he.continuous he0 he1
  apply le_antisymm _ hsub
  have hpre := (isPreconnected_range hc).preimage_of_isClosedMap he.injective
    (he.continuous.isClosedEmbedding he.injective).isClosedMap hsub
  have ha : (0 : I) ∈ e ⁻¹' range (segment hn p q) := ⟨0, (segment_zero hn p q).trans he0.symm⟩
  have hb : (1 : I) ∈ e ⁻¹' range (segment hn p q) := ⟨1, (segment_one hn p q).trans he1.symm⟩
  rintro _ ⟨t, rfl⟩
  exact hpre.Icc_subset ha hb ⟨t.property.1, t.property.2⟩

theorem factor_height {P : Type} [MetricSpace P] (hn : ∀ t, 0 ≤ h t) (h0 : h 0 = 0) (h1 : h 1 = 0)
    (f : C(I, P)) (embed : C(P, OMA.S_mo_265883.L2)) (hbound : ∀ s t,
      dist (f s) (f t) ≤ h s + h t - 2 * trough h s t) :
    OMA.S_mo_265883.FactorsThroughDendriteLoop (embed ∘ f) := by
  have hs := top_surjective hn h0
  let g : Tree h → P := f ∘ surjInv hs
  have hg : ∀ t, g (top hn t) = f t := by
    intro t
    have hr := rightInverse_surjInv hs (top hn t)
    have hp := hbound (surjInv hs (top hn t)) t
    rw [← dist_top hn, hr, dist_self] at hp
    exact dist_eq_zero.mp (le_antisymm hp dist_nonneg)
  have hgLip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨s, rfl⟩ := hs x
    obtain ⟨t, rfl⟩ := hs y
    simpa only [hg, NNReal.coe_one, one_mul, dist_top] using hbound s t
  refine ⟨Tree h, inferInstance, tree_compact hn h0, tree_locallyPathConnected hn,
    uniquelyArcwiseConnected hn, ⟨top hn, top_continuous hn⟩, ?_, embed.comp ⟨g, hgLip.continuous⟩,
    fun t => congrArg embed (hg t).symm⟩
  change top hn 0 = top hn 1
  apply dist_eq_zero.mp
  rw [dist_top, h0, h1]
  have htr : trough h (0 : I) 1 = 0 := le_antisymm
    (h0 ▸ trough_le h left_mem_uIcc) (le_trough h fun t _ => hn t)
  rw [htr]
  ring

def Controls {P : Type} [MetricSpace P] (h : C(I, ℝ)) (f : C(I, P)) : Prop :=
  ∀ s t, dist (f s) (f t) ≤ h s + h t - 2 * trough h s t

theorem controls_ordered {P : Type} [MetricSpace P] {h : C(I, ℝ)} {f : C(I, P)}
    (H : ∀ s t : I, s ≤ t → dist (f s) (f t) ≤ h s + h t - 2 * trough h s t) :
    Controls h f := by
  intro s t
  rcases le_total s t with hst | hts
  · exact H s t hst
  · rw [dist_comm, add_comm, trough_comm]
    exact H t s hts

theorem controls_refine {P : Type} [NormedAddCommGroup P] {h : C(I, ℝ)} {f : C(I, P)}
    (hf : Controls h f) (reparam : C(I, I)) (hr : Monotone reparam)
    (extra : C(I, ℝ)) (move : C(I, P)) (extra_nonneg : ∀ u, 0 ≤ extra u)
    (move_bound : ∀ u, ‖move u‖ ≤ extra u)
    (hair : ∀ u, 0 < extra u →
      ∃ a b : I, u ∈ Ioo a b ∧ extra a = 0 ∧ extra b = 0 ∧
        (∀ t ∈ Icc a b, reparam t = reparam u) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (move s) (move t) ≤ |extra s - extra t|)) :
    Controls (h.comp reparam + extra) (f.comp reparam + move) := by
  let H := h.comp reparam + extra
  let F := f.comp reparam + move
  apply controls_ordered
  intro s t hst
  have hh (t : I) : H t = h (reparam t) + extra t := rfl
  have hF (t : I) : F t = f (reparam t) + move t := rfl
  obtain ⟨v, hv, hvmin⟩ := trough_attained h (reparam s) (reparam t)
  rw [uIcc_of_le (hr hst)] at hv
  obtain ⟨u, hu, hru⟩ := intermediate_value_Icc hst reparam.continuous.continuousOn hv
  have withZero (w : I) (hw : w ∈ Icc s t) (hwzero : extra w = 0)
      (hwr : reparam w = v) : dist (F s) (F t) ≤ H s + H t - 2 * trough H s t := by
    have hmin := trough_le H (show w ∈ uIcc s t by rwa [uIcc_of_le hst])
    rw [hh, hwzero, add_zero, hwr, hvmin] at hmin
    have hD : dist (F s) (F t) ≤
        dist (f (reparam s)) (f (reparam t)) + ‖move s‖ + ‖move t‖ := by
      have hsD : dist (F s) (f (reparam s)) = ‖move s‖ := by
        rw [hF, dist_eq_norm]
        congr 1
        abel
      have htD : dist (f (reparam t)) (F t) = ‖move t‖ := by
        rw [dist_comm, hF, dist_eq_norm]
        congr 1
        abel
      have htD₂ := dist_triangle (f (reparam s)) (f (reparam t)) (F t)
      have hsD₂ := dist_triangle (F s) (f (reparam s)) (F t)
      rw [hsD] at hsD₂
      rw [htD] at htD₂
      linarith
    rw [hh, hh]
    linarith [hf (reparam s) (reparam t), move_bound s, move_bound t]
  by_cases hzero : extra u = 0
  · exact withZero u hu hzero hru
  obtain ⟨a, b, huab, ha0, hb0, habr, habm⟩ :=
    hair u (lt_of_le_of_ne (extra_nonneg u) (Ne.symm hzero))
  by_cases hsa : s ≤ a
  · exact withZero a ⟨hsa, huab.1.le.trans hu.2⟩ ha0
      ((habr a ⟨le_rfl,huab.1.le.trans huab.2.le⟩).trans hru)
  by_cases hbt : b ≤ t
  · exact withZero b ⟨hu.1.trans huab.2.le,hbt⟩ hb0
      ((habr b ⟨huab.1.le.trans huab.2.le,le_rfl⟩).trans hru)
  have hsab : s ∈ Icc a b := ⟨le_of_not_ge hsa, hst.trans (le_of_not_ge hbt)⟩
  have htab : t ∈ Icc a b := ⟨hsab.1.trans hst, le_of_not_ge hbt⟩
  have hms := trough_le H (s := s) (t := t) left_mem_uIcc
  have hmt := trough_le H (s := s) (t := t) right_mem_uIcc
  have hsame := habm s hsab t htab
  have hrst : reparam s = reparam t := (habr s hsab).trans (habr t htab).symm
  have hd : dist (F s) (F t) = dist (move s) (move t) := by
    rw [hF, hF, hrst, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [hd]
  refine hsame.trans (abs_le.mpr ?_)
  change -(H s + H t - 2 * trough H s t) ≤ extra s - extra t ∧
    extra s - extra t ≤ H s + H t - 2 * trough H s t
  rw [hh s, hh t, hrst] at ⊢
  rw [hh s, hrst] at hms
  rw [hh t] at hmt
  constructor <;> linarith

theorem trough_stable (h k : C(I, ℝ)) (s t : I) :
    |trough h s t - trough k s t| ≤ dist h k := by
  obtain ⟨u, hu, hmin⟩ := trough_attained h s t
  obtain ⟨v, hv, kmin⟩ := trough_attained k s t
  have huv := ContinuousMap.dist_apply_le_dist (f := h) (g := k) u
  have hvu := ContinuousMap.dist_apply_le_dist (f := h) (g := k) v
  rw [Real.dist_eq] at huv hvu
  have hu' := trough_le k hu
  have hv' := trough_le h hv
  rw [abs_le] at huv hvu ⊢
  constructor <;> linarith [huv.1, hvu.2]

theorem controls_limit {P : Type} [MetricSpace P] {H : ℕ → C(I, ℝ)} {F : ℕ → C(I, P)}
    {h : C(I, ℝ)} {f : C(I, P)}
    (hH : Tendsto H atTop (𝓝 h)) (hF : Tendsto F atTop (𝓝 f))
    (hcontrol : ∀ n, Controls (H n) (F n)) : Controls h f := by
  intro s t
  have hh (u : I) : Tendsto (fun n => H n u) atTop (𝓝 (h u)) :=
    (continuous_eval_const u).tendsto h |>.comp hH
  have hf (u : I) : Tendsto (fun n => F n u) atTop (𝓝 (f u)) :=
    (continuous_eval_const u).tendsto f |>.comp hF
  have hv : Tendsto (fun n => trough (H n) s t) atTop (𝓝 (trough h s t)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hb (n : ℕ) := trough_stable (H n) h s t
    simp only [Real.dist_eq] at *
    exact squeeze_zero (fun n => abs_nonneg _) hb (by
      simpa only [dist_self] using hH.dist (tendsto_const_nhds (x := h)))
  exact le_of_tendsto_of_tendsto ((hf s).dist (hf t))
    (((hh s).add (hh t)).sub (tendsto_const_nhds.mul hv))
    (Eventually.of_forall fun n => hcontrol n s t)

end OMA.X_mo_265883

namespace OMA.X_mo_265883

abbrev Plane := ℝ × ℝ

noncomputable def gridCoord {m : ℕ} (i : Fin m) (t : I) : ℝ :=
  (m : ℝ) * (t : ℝ) - (i.val : ℝ)

def gridCell {m : ℕ} (i : Fin m) : Set I :=
  {t | gridCoord i t ∈ (I : Set ℝ)}

theorem grid_cover {m : ℕ} (hm : 0 < m) (t : I) : ∃ i : Fin m, t ∈ gridCell i := by
  let x : ℝ := (m : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg m) t.property.1
  have hxm : x ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) t.property.2
  let n := ⌊x⌋₊
  have hn := Nat.floor_le hx0
  have hn' := Nat.lt_floor_add_one x
  change (n : ℝ) ≤ x at hn
  change x < (n : ℝ) + 1 at hn'
  by_cases hnm : n < m
  · refine ⟨⟨n, hnm⟩, ?_⟩
    change x - (n : ℝ) ∈ (I : Set ℝ)
    exact ⟨by linarith, by linarith⟩
  · have hnm' : (m : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hnm
    have h1 : m - 1 + 1 = m := by omega
    have h1' : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h1
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    change x - ((m - 1 : ℕ) : ℝ) ∈ (I : Set ℝ)
    exact ⟨by linarith, by linarith⟩

noncomputable def gridIndex {m : ℕ} (hm : 0 < m) (t : I) : Fin m :=
  (grid_cover hm t).choose

theorem gridIndex_mem {m : ℕ} (hm : 0 < m) (t : I) :
    t ∈ gridCell (gridIndex hm t) := (grid_cover hm t).choose_spec

noncomputable def gridMap {m : ℕ} {A : Type*} (hm : 0 < m) (f : Fin m → ℝ → A)
    (t : I) : A :=
  f (gridIndex hm t) (gridCoord (gridIndex hm t) t)

theorem grid_overlap {m : ℕ} {i j : Fin m} {t : I} (hit : t ∈ gridCell i)
    (hjt : t ∈ gridCell j) (hij : i < j) :
    j.val = i.val + 1 ∧ gridCoord i t = 1 ∧ gridCoord j t = 0 := by
  have hlt : (i.val : ℝ) + 1 ≤ j.val := by
    have h : i.val + 1 ≤ j.val := hij
    exact_mod_cast h
  have h₁ := hit.2
  have h₂ := hjt.1
  change (m : ℝ) * (t : ℝ) - i.val ≤ 1 at h₁
  change 0 ≤ (m : ℝ) * (t : ℝ) - j.val at h₂
  have heq : (j.val : ℝ) = (i.val : ℝ) + 1 := by linarith
  exact ⟨by exact_mod_cast heq, by unfold gridCoord; linarith, by unfold gridCoord; linarith⟩

theorem gridMap_eq {m : ℕ} {A : Type*} (hm : 0 < m) (f : Fin m → ℝ → A)
    (hf : ∀ i j : Fin m, j.val = i.val + 1 → f i 1 = f j 0)
    {t : I} {i : Fin m} (hi : t ∈ gridCell i) :
    gridMap hm f t = f i (gridCoord i t) := by
  unfold gridMap
  have hidx := gridIndex_mem hm t
  rcases lt_trichotomy (gridIndex hm t) i with hlt | heq | hgt
  · obtain ⟨hn, h1, h0⟩ := grid_overlap hidx hi hlt
    rw [h1, h0, hf _ _ hn]
  · rw [heq]
  · obtain ⟨hn, h1, h0⟩ := grid_overlap hi hidx hgt
    rw [h1, h0, hf _ _ hn]

theorem gridMap_continuous {m : ℕ} {A : Type*} [TopologicalSpace A] (hm : 0 < m)
    (f : Fin m → ℝ → A)
    (hf : ∀ i j : Fin m, j.val = i.val + 1 → f i 1 = f j 0)
    (hcont : ∀ i, Continuous (f i)) :
    Continuous (gridMap hm f) := by
  have hcover : ⋃ i : Fin m, gridCell i = univ :=
    eq_univ_of_forall fun t => mem_iUnion.2 (grid_cover hm t)
  apply (locallyFinite_of_finite gridCell).continuous hcover
  · intro i
    exact isClosed_Icc.preimage (by unfold gridCoord; fun_prop)
  · intro i
    apply ((hcont i).comp (show Continuous (gridCoord i) by unfold gridCoord; fun_prop)).continuousOn.congr
    intro t ht
    exact gridMap_eq hm f hf ht

theorem gridCoord_zero {m : ℕ} (hm : 0 < m) :
    gridCoord (⟨0, hm⟩ : Fin m) 0 = 0 := by
  unfold gridCoord
  rw [show ((0 : I) : ℝ) = 0 from rfl]
  norm_num

theorem gridCoord_one {m : ℕ} (hm : 0 < m) :
    gridCoord (⟨m - 1, by omega⟩ : Fin m) 1 = 1 := by
  change (m : ℝ) * 1 - ((m - 1 : ℕ) : ℝ) = 1
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

theorem gridMap_zero {m : ℕ} {A : Type*} (hm : 0 < m) (f : Fin m → ℝ → A)
    (hf : ∀ i j : Fin m, j.val = i.val + 1 → f i 1 = f j 0) :
    gridMap hm f 0 = f ⟨0, hm⟩ 0 := by
  have hc := gridCoord_zero hm
  have hh : (0 : I) ∈ gridCell ⟨0, hm⟩ := by change _ ∈ (I : Set ℝ); rw [hc]; exact ⟨by norm_num, by norm_num⟩
  rw [gridMap_eq hm f hf hh, hc]

theorem gridMap_one {m : ℕ} {A : Type*} (hm : 0 < m) (f : Fin m → ℝ → A)
    (hf : ∀ i j : Fin m, j.val = i.val + 1 → f i 1 = f j 0) :
    gridMap hm f 1 = f ⟨m - 1, by omega⟩ 1 := by
  have hc := gridCoord_one hm
  have hh : (1 : I) ∈ gridCell (⟨m - 1, by omega⟩ : Fin m) := by
    change _ ∈ (I : Set ℝ)
    rw [hc]
    exact ⟨by norm_num, by norm_num⟩
  rw [gridMap_eq hm f hf hh, hc]

def outerIndex {m : ℕ} (k : Fin (4 * m)) : Fin m :=
  ⟨k.val / 4, by have := k.isLt; omega⟩

def innerIndex {m : ℕ} (k : Fin (4 * m)) : Fin 4 :=
  ⟨k.val % 4, by omega⟩

theorem gridCoord_refine {m : ℕ} (k : Fin (4 * m)) (t : I) :
    gridCoord (outerIndex k) t = ((innerIndex k).val + gridCoord k t) / 4 := by
  have hk : ((k.val / 4 : ℕ) : ℝ) * 4 + (k.val % 4 : ℕ) = k.val := by
    exact_mod_cast (show k.val / 4 * 4 + k.val % 4 = k.val by omega)
  unfold gridCoord outerIndex innerIndex
  push_cast
  linarith

theorem gridCell_refine {m : ℕ} {k : Fin (4 * m)} {t : I} (ht : t ∈ gridCell k) :
    t ∈ gridCell (outerIndex k) := by
  change gridCoord (outerIndex k) t ∈ (I : Set ℝ)
  rw [gridCoord_refine]
  have h0 : 0 ≤ ((innerIndex k).val : ℝ) := Nat.cast_nonneg _
  have h3 : ((innerIndex k).val : ℝ) ≤ 3 := by
    exact_mod_cast (show (innerIndex k).val ≤ 3 from Nat.le_of_lt_succ (innerIndex k).isLt)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem gridCell_order {m : ℕ} {i j : Fin m} {s t : I} (hsi : s ∈ gridCell i)
    (htj : t ∈ gridCell j) (hst : s < t) : i ≤ j := by
  by_contra! hc
  have hx : (j.val : ℝ) + 1 ≤ i.val := by
    exact_mod_cast (show j.val + 1 ≤ i.val from hc)
  have hy := hsi.1
  have hz := htj.2
  simp only [gridCoord] at hy hz
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := i.isLt; omega)
  have hw := mul_lt_mul_of_pos_left (show (s : ℝ) < (t : ℝ) from hst) hm
  linarith

structure Tile where
  start : Plane
  finish : Plane
  verticalFirst : Bool

noncomputable def midpoint (x y : Plane) : Plane := (1 / 2 : ℝ) • (x + y)

def Tile.bend (T : Tile) : Plane :=
  if T.verticalFirst then (T.start.1, T.finish.2) else (T.finish.1, T.start.2)

noncomputable def Tile.center (T : Tile) : Plane := midpoint T.start T.finish

noncomputable def Tile.width (T : Tile) : ℝ := dist T.start T.finish

noncomputable def Tile.child (T : Tile) (j : Fin 4) : Tile :=
  ![⟨T.start, T.center, T.verticalFirst⟩, ⟨T.center, T.bend, !T.verticalFirst⟩,
    ⟨T.bend, T.center, !T.verticalFirst⟩, ⟨T.center, T.finish, T.verticalFirst⟩] j

@[simp] theorem Tile.child_start (T : Tile) : (T.child 0).start = T.start := rfl

@[simp] theorem Tile.child_finish (T : Tile) : (T.child 3).finish = T.finish := rfl

theorem Tile.child_join (T : Tile) (i j : Fin 4) (h : j.val = i.val + 1) :
    (T.child i).finish = (T.child j).start := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

theorem Tile.child_width (T : Tile) (j : Fin 4) : (T.child j).width = T.width / 2 := by
  rcases T with ⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩,hv⟩
  simp only [Tile.width, Prod.dist_eq, Real.dist_eq]
  have h₁ : |a₁ - (1 / 2) * (a₁ + c₁)| = |a₁ - c₁| / 2 := by
    rw [show a₁ - (1 / 2) * (a₁ + c₁) = (a₁ - c₁) / 2 by ring]
    norm_num [abs_div]
  have h₂ : |a₂ - (1 / 2) * (a₂ + c₂)| = |a₂ - c₂| / 2 := by
    rw [show a₂ - (1 / 2) * (a₂ + c₂) = (a₂ - c₂) / 2 by ring]
    norm_num [abs_div]
  have h₃ : |c₁ - (1 / 2) * (a₁ + c₁)| = |a₁ - c₁| / 2 := by
    rw [← abs_neg, show -(c₁ - (1 / 2) * (a₁ + c₁)) = (a₁ - c₁) / 2 by ring]
    norm_num [abs_div]
  have h₄ : |c₂ - (1 / 2) * (a₂ + c₂)| = |a₂ - c₂| / 2 := by
    rw [← abs_neg, show -(c₂ - (1 / 2) * (a₂ + c₂)) = (a₂ - c₂) / 2 by ring]
    norm_num [abs_div]
  simp only [one_div] at h₁ h₂ h₃ h₄
  rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases j <;> cases hv <;>
    simp [Tile.child, Tile.center, Tile.bend, midpoint]
  all_goals
    simp only [abs_sub_comm (2⁻¹ * (a₁ + c₁)), abs_sub_comm (2⁻¹ * (a₂ + c₂)),
      h₁, h₂, h₃, h₄]

inductive View
  | legs
  | diagonal

noncomputable def Tile.walk (v : View) (T : Tile) (u : ℝ) : Plane :=
  match v with
  | .legs => T.start + min (2 * u) 1 • (T.bend - T.start) +
      max (2 * u - 1) 0 • (T.finish - T.bend)
  | .diagonal => T.start + u • (T.finish - T.start)

theorem Tile.walk_continuous (v : View) (T : Tile) : Continuous (T.walk v) := by
  cases v <;> unfold Tile.walk <;> fun_prop

@[simp] theorem Tile.walk_zero (v : View) (T : Tile) : T.walk v 0 = T.start := by
  cases v <;> simp [Tile.walk]

@[simp] theorem Tile.walk_one (v : View) (T : Tile) : T.walk v 1 = T.finish := by
  cases v <;> norm_num [Tile.walk, min_def, max_def] <;> abel

noncomputable def clip (b u : ℝ) : ℝ := max 0 (min b u)

theorem clip_continuous (b : ℝ) : Continuous (clip b) := by unfold clip; fun_prop

theorem clip_monotone (b : ℝ) : Monotone (clip b) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl hxy)

theorem clip_zero {b u : ℝ} (hu : u ≤ 0) : clip b u = 0 :=
  max_eq_left ((min_le_right _ _).trans hu)

theorem clip_middle {b u : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) : clip b u = u := by
  rw [clip, min_eq_right hub, max_eq_right hu]

theorem clip_full {b u : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u) : clip b u = b := by
  rw [clip, min_eq_left hbu, max_eq_right hb]

noncomputable def progress (v : View) (u : ℝ) : ℝ :=
  match v with
  | .legs => clip (1/4) (2*u) + clip (1/2) (2*u-3/4) + clip (1/4) (2*u-7/4)
  | .diagonal => clip (1/2) (2*u) + clip (1/2) (2*u-3/2)

noncomputable def leftExcursion (u : ℝ) : ℝ := max 0 (min (8*u-1) (3-8*u))

noncomputable def rightExcursion (u : ℝ) : ℝ := max 0 (min (8*u-5) (7-8*u))

noncomputable def midExcursion (u : ℝ) : ℝ := max 0 (min (4*u-1) (3-4*u))

noncomputable def addHeight (v : View) (S u : ℝ) : ℝ :=
  match v with
  | .legs => (S / 2) * (leftExcursion u + rightExcursion u)
  | .diagonal => (S / 2) * midExcursion u

noncomputable def displacement (v : View) (T : Tile) (u : ℝ) : Plane :=
  match v with
  | .legs =>
    leftExcursion u • ((1 / 2 : ℝ) • (T.finish - T.bend)) +
      rightExcursion u • ((1 / 2 : ℝ) • (T.start - T.bend))
  | .diagonal => midExcursion u • (T.bend - T.center)

theorem progress_continuous (v : View) : Continuous (progress v) := by
  cases v <;> unfold progress clip <;> fun_prop

theorem progress_monotone (v : View) : Monotone (progress v) := by
  intro x y hxy
  cases v
  · exact add_le_add
      (add_le_add (clip_monotone _ (by linarith)) (clip_monotone _ (by linarith)))
      (clip_monotone _ (by linarith))
  · exact add_le_add (clip_monotone _ (by linarith)) (clip_monotone _ (by linarith))

@[simp] theorem progress_zero (v : View) : progress v 0 = 0 := by
  cases v <;> norm_num [progress, clip, min_def, max_def]

@[simp] theorem progress_one (v : View) : progress v 1 = 1 := by
  cases v <;> norm_num [progress, clip, min_def, max_def]

theorem progress_mem (v : View) {u : ℝ} (hu : u ∈ (I : Set ℝ)) :
    progress v u ∈ (I : Set ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa only [progress_zero] using progress_monotone v hu.1
  · simpa only [progress_one] using progress_monotone v hu.2

theorem addHeight_continuous (v : View) (S : ℝ) : Continuous (addHeight v S) := by
  cases v <;> unfold addHeight leftExcursion rightExcursion midExcursion <;> fun_prop

theorem displacement_continuous (v : View) (T : Tile) : Continuous (displacement v T) := by
  cases v <;> unfold displacement leftExcursion rightExcursion midExcursion <;> fun_prop

@[simp] theorem addHeight_zero (v : View) (S : ℝ) : addHeight v S 0 = 0 := by
  cases v <;> norm_num [addHeight, leftExcursion, rightExcursion, midExcursion, min_def, max_def]

@[simp] theorem addHeight_one (v : View) (S : ℝ) : addHeight v S 1 = 0 := by
  cases v <;> norm_num [addHeight, leftExcursion, rightExcursion, midExcursion, min_def, max_def]

@[simp] theorem displacement_zero (v : View) (T : Tile) : displacement v T 0 = 0 := by
  cases v <;> norm_num [displacement, leftExcursion, rightExcursion, midExcursion, min_def, max_def]

@[simp] theorem displacement_one (v : View) (T : Tile) : displacement v T 1 = 0 := by
  cases v <;> norm_num [displacement, leftExcursion, rightExcursion, midExcursion, min_def, max_def]

theorem addHeight_nonnegative (v : View) {S : ℝ} (hS : 0 ≤ S) (u : ℝ) :
    0 ≤ addHeight v S u := by
  cases v <;> unfold addHeight leftExcursion rightExcursion midExcursion <;> positivity

theorem leftExcursion_zero_of_le {u : ℝ} (h : u ≤ 1 / 8) : leftExcursion u = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem leftExcursion_zero_of_ge {u : ℝ} (h : 3 / 8 ≤ u) : leftExcursion u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem rightExcursion_zero_of_le {u : ℝ} (h : u ≤ 5 / 8) : rightExcursion u = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem rightExcursion_zero_of_ge {u : ℝ} (h : 7 / 8 ≤ u) : rightExcursion u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem midExcursion_zero_of_le {u : ℝ} (h : u ≤ 1 / 4) : midExcursion u = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem midExcursion_zero_of_ge {u : ℝ} (h : 3 / 4 ≤ u) : midExcursion u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem leftExcursion_le_one (u : ℝ) : leftExcursion u ≤ 1 := by
  apply max_le (by norm_num)
  rcases le_total u (1/4) with hu | hu
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem rightExcursion_le_one (u : ℝ) : rightExcursion u ≤ 1 := by
  apply max_le (by norm_num)
  rcases le_total u (3/4) with hu | hu
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem midExcursion_le_one (u : ℝ) : midExcursion u ≤ 1 := by
  apply max_le (by norm_num)
  rcases le_total u (1/2) with hu | hu
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem addHeight_le_half (v : View) {S : ℝ} (hS : 0 ≤ S) (u : ℝ) :
    addHeight v S u ≤ S / 2 := by
  cases v
  · unfold addHeight
    apply mul_le_of_le_one_right (by positivity)
    rcases le_total u (1/2) with hu | hu
    · rw [rightExcursion_zero_of_le (by linarith), add_zero]
      exact leftExcursion_le_one u
    · rw [leftExcursion_zero_of_ge (by linarith), zero_add]
      exact rightExcursion_le_one u
  · exact mul_le_of_le_one_right (by positivity) (midExcursion_le_one u)

theorem progress_left_hair {u : ℝ} (h₁ : 1/8 ≤ u) (h₂ : u ≤ 3/8) :
    progress .legs u = 1/4 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_zero (by linarith),
    clip_zero (by linarith)]
  ring

theorem progress_right_hair {u : ℝ} (h₁ : 5/8 ≤ u) (h₂ : u ≤ 7/8) :
    progress .legs u = 3/4 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_full (by norm_num) (by linarith),
    clip_zero (by linarith)]
  ring

theorem progress_mid_hair {u : ℝ} (h₁ : 1/4 ≤ u) (h₂ : u ≤ 3/4) :
    progress .diagonal u = 1/2 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_zero (by linarith)]
  ring

theorem progress_legs_start {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1/8) :
    progress .legs u = 2*u := by
  rw [progress, clip_middle (by linarith) (by linarith), clip_zero (by linarith),
    clip_zero (by linarith)]
  ring

theorem progress_legs_middle {u : ℝ} (hu0 : 3/8 ≤ u) (hu1 : u ≤ 5/8) :
    progress .legs u = 2*u - 1/2 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_middle (by linarith) (by linarith),
    clip_zero (by linarith)]
  ring

theorem progress_legs_finish {u : ℝ} (hu0 : 7/8 ≤ u) (hu1 : u ≤ 1) :
    progress .legs u = 2*u - 1 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_full (by norm_num) (by linarith),
    clip_middle (by linarith) (by linarith)]
  ring

theorem progress_diagonal_start {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4) :
    progress .diagonal u = 2*u := by
  rw [progress, clip_middle (by linarith) (by linarith), clip_zero (by linarith)]
  ring

theorem progress_diagonal_finish {u : ℝ} (hu0 : 3/4 ≤ u) (hu1 : u ≤ 1) :
    progress .diagonal u = 2*u - 1 := by
  rw [progress, clip_full (by norm_num) (by linarith), clip_middle (by linarith) (by linarith)]
  ring

theorem leftExcursion_rise {u : ℝ} (h₁ : 1/8 ≤ u) (h₂ : u ≤ 1/4) :
    leftExcursion u = 8*u-1 := by
  rw [leftExcursion, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem leftExcursion_fall {u : ℝ} (h₁ : 1/4 ≤ u) (h₂ : u ≤ 3/8) :
    leftExcursion u = 3-8*u := by
  rw [leftExcursion, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem rightExcursion_rise {u : ℝ} (h₁ : 5/8 ≤ u) (h₂ : u ≤ 3/4) :
    rightExcursion u = 8*u-5 := by
  rw [rightExcursion, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem rightExcursion_fall {u : ℝ} (h₁ : 3/4 ≤ u) (h₂ : u ≤ 7/8) :
    rightExcursion u = 7-8*u := by
  rw [rightExcursion, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem midExcursion_rise {u : ℝ} (h₁ : 1/4 ≤ u) (h₂ : u ≤ 1/2) :
    midExcursion u = 4*u-1 := by
  rw [midExcursion, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem midExcursion_fall {u : ℝ} (h₁ : 1/2 ≤ u) (h₂ : u ≤ 3/4) :
    midExcursion u = 3-4*u := by
  rw [midExcursion, min_eq_right (by linarith), max_eq_right (by linarith)]

set_option maxHeartbeats 4000000 in
theorem tile_refine_walk (v : View) (T : Tile) (j : Fin 4) {u : ℝ} (hu : u ∈ (I : Set ℝ)) :
    (T.child j).walk v u = T.walk v (progress v ((j.val + u) / 4)) +
      displacement v T ((j.val + u) / 4) := by
  obtain ⟨hu0,hu1⟩ := hu
  change 0 ≤ u at hu0
  change u ≤ 1 at hu1
  cases v <;> fin_cases j <;> by_cases hu2 : u ≤ 1/2
  all_goals
    norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_add]
    first
    | rw [progress_legs_start (by linarith) (by linarith)]
    | rw [progress_left_hair (by linarith) (by linarith)]
    | rw [progress_legs_middle (by linarith) (by linarith)]
    | rw [progress_right_hair (by linarith) (by linarith)]
    | rw [progress_legs_finish (by linarith) (by linarith)]
    | rw [progress_diagonal_start (by linarith) (by linarith)]
    | rw [progress_mid_hair (by linarith) (by linarith)]
    | rw [progress_diagonal_finish (by linarith) (by linarith)]
    simp only [displacement]
    repeat' first
    | rw [leftExcursion_zero_of_le (by linarith)]
    | rw [leftExcursion_zero_of_ge (by linarith)]
    | rw [leftExcursion_rise (by linarith) (by linarith)]
    | rw [leftExcursion_fall (by linarith) (by linarith)]
    | rw [rightExcursion_zero_of_le (by linarith)]
    | rw [rightExcursion_zero_of_ge (by linarith)]
    | rw [rightExcursion_rise (by linarith) (by linarith)]
    | rw [rightExcursion_fall (by linarith) (by linarith)]
    | rw [midExcursion_zero_of_le (by linarith)]
    | rw [midExcursion_zero_of_ge (by linarith)]
    | rw [midExcursion_rise (by linarith) (by linarith)]
    | rw [midExcursion_fall (by linarith) (by linarith)]
    rcases T with ⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩,d⟩
    cases d
    all_goals
      simp [Tile.walk, Tile.child, Tile.center, Tile.bend, midpoint, Prod.ext_iff,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_smul, Prod.snd_smul,
        smul_eq_mul, min_def, max_def]
      all_goals
        constructor <;> (try split_ifs) <;> norm_num at * <;>
          (first | (solve | ring | (exfalso; linarith)) | skip)
  all_goals
    have hcorner : 2 * (2 * ((2 + u) / 4) - 1 / 2) ≤ 1 := by assumption
    have hz : u = 0 := le_antisymm (by linarith only [hcorner]) hu0
    rw [hz]
    norm_num <;> ring

structure Tiling (m : ℕ) (start finish : Plane) where
  tile : Fin m → Tile
  positive : 0 < m
  first : (tile ⟨0, positive⟩).start = start
  last : (tile ⟨m - 1, by omega⟩).finish = finish
  joined : ∀ i j : Fin m, j.val = i.val + 1 → (tile i).finish = (tile j).start

variable {m : ℕ} {A B : Plane}

noncomputable def Tiling.refine (T : Tiling m A B) : Tiling (4 * m) A B where
  tile k := (T.tile (outerIndex k)).child (innerIndex k)
  positive := by have := T.positive; omega
  first := by simpa [outerIndex, innerIndex] using T.first
  last := by
    have hm := T.positive
    have ho : outerIndex (⟨4 * m - 1, by omega⟩ : Fin (4 * m)) =
        (⟨m - 1, by omega⟩ : Fin m) := by
      apply Fin.ext
      change (4 * m - 1) / 4 = m - 1
      omega
    have hi : innerIndex (⟨4 * m - 1, by omega⟩ : Fin (4 * m)) = 3 := by
      apply Fin.ext
      change (4 * m - 1) % 4 = 3
      omega
    rw [ho, hi, Tile.child_finish]
    exact T.last
  joined i j hij := by
    by_cases hi : i.val % 4 = 3
    · have h1 : innerIndex i = 3 := Fin.ext hi
      have h2 : innerIndex j = 0 := Fin.ext (by change j.val % 4 = 0; omega)
      rw [h1, h2, Tile.child_finish, Tile.child_start]
      apply T.joined
      change j.val / 4 = i.val / 4 + 1
      omega
    · have h₁ : outerIndex i = outerIndex j := Fin.ext (by
        change i.val / 4 = j.val / 4
        omega)
      rw [h₁]
      apply Tile.child_join
      change j.val % 4 = i.val % 4 + 1
      omega

theorem Tiling.width_refine (T : Tiling m A B) {S : ℝ} (hS : ∀ i, (T.tile i).width ≤ S)
    (k : Fin (4 * m)) : (T.refine.tile k).width ≤ S / 2 := by
  change ((T.tile (outerIndex k)).child (innerIndex k)).width ≤ _
  rw [Tile.child_width]
  linarith [hS (outerIndex k)]

theorem Tiling.walk_join (T : Tiling m A B) (v : View) (i j : Fin m) (hij : j.val = i.val + 1) :
    (T.tile i).walk v 1 = (T.tile j).walk v 0 := by
  simpa only [Tile.walk_one, Tile.walk_zero] using T.joined i j hij

noncomputable def Tiling.walk (T : Tiling m A B) (v : View) : Path A B where
  toFun := gridMap T.positive (fun i => (T.tile i).walk v)
  continuous_toFun := gridMap_continuous T.positive _ (T.walk_join v) (fun i => (T.tile i).walk_continuous v)
  source' := by
    rw [gridMap_zero _ _ (T.walk_join v), Tile.walk_zero]
    exact T.first
  target' := by
    rw [gridMap_one _ _ (T.walk_join v), Tile.walk_one]
    exact T.last

theorem Tiling.walk_apply (T : Tiling m A B) (v : View) {t : I} {i : Fin m} (ht : t ∈ gridCell i) :
    T.walk v t = (T.tile i).walk v (gridCoord i t) :=
  gridMap_eq T.positive _ (T.walk_join v) ht

noncomputable def localProgress (v : View) (i : Fin m) (u : ℝ) : ℝ :=
  (i.val + progress v u) / (m : ℝ)

theorem localProgress_join (v : View) (i j : Fin m) (hij : j.val = i.val + 1) :
    localProgress v i 1 = localProgress v j 0 := by
  simp [localProgress, hij, Nat.cast_add]

noncomputable def gridProgressReal (v : View) (hm : 0 < m) : C(I, ℝ) :=
  ⟨gridMap hm (localProgress v),
    gridMap_continuous hm _ (localProgress_join v) (fun i =>
      ((continuous_const.add (progress_continuous v)).div_const _))⟩

theorem gridProgressReal_apply (v : View) (hm : 0 < m) {t : I} {i : Fin m} (ht : t ∈ gridCell i) :
    gridProgressReal v hm t = localProgress v i (gridCoord i t) :=
  gridMap_eq hm _ (localProgress_join v) ht

theorem gridProgressReal_mem (v : View) (hm : 0 < m) (t : I) : gridProgressReal v hm t ∈ (I : Set ℝ) := by
  obtain ⟨i, hi⟩ := grid_cover hm t
  rw [gridProgressReal_apply v hm hi, localProgress]
  have hu := progress_mem v hi
  have him : (i.val : ℝ) + 1 ≤ m := by
    exact_mod_cast (show i.val + 1 ≤ m from i.isLt)
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hm)).2 (by linarith [hu.2])⟩

noncomputable def gridProgress (v : View) (hm : 0 < m) : C(I, I) :=
  ⟨fun t => ⟨gridProgressReal v hm t, gridProgressReal_mem v hm t⟩,
    (gridProgressReal v hm).continuous.subtype_mk (gridProgressReal_mem v hm)⟩

theorem gridProgress_coord (v : View) (hm : 0 < m) {t : I} {i : Fin m} (ht : t ∈ gridCell i) :
    gridCoord i (gridProgress v hm t) = progress v (gridCoord i t) := by
  change (m : ℝ) * gridProgressReal v hm t - i.val = _
  rw [gridProgressReal_apply v hm ht, localProgress]
  field_simp
  <;> ring

theorem gridProgress_stays (v : View) (hm : 0 < m) {t : I} {i : Fin m} (ht : t ∈ gridCell i) :
    gridProgress v hm t ∈ gridCell i := by
  change gridCoord i (gridProgress v hm t) ∈ (I : Set ℝ)
  rw [gridProgress_coord v hm ht]
  exact progress_mem v ht

theorem gridProgress_monotone (v : View) (hm : 0 < m) : Monotone (gridProgress v hm) := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  obtain ⟨i, hi⟩ := grid_cover hm s
  obtain ⟨j, hj⟩ := grid_cover hm t
  change gridProgressReal v hm s ≤ gridProgressReal v hm t
  rw [gridProgressReal_apply v hm hi, gridProgressReal_apply v hm hj, localProgress, localProgress]
  rcases (gridCell_order hi hj hst).eq_or_lt with rfl | hij
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    apply add_le_add_right
    apply progress_monotone
    unfold gridCoord
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst.le) (Nat.cast_nonneg _)) _
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    have h₁ : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith [(progress_mem v hi).2, (progress_mem v hj).1]

@[simp] theorem gridProgress_zero (v : View) (hm : 0 < m) : gridProgress v hm 0 = 0 := by
  apply Subtype.ext
  change gridMap hm (localProgress v) 0 = 0
  rw [gridMap_zero hm _ (localProgress_join v)]
  simp [localProgress]

@[simp] theorem gridProgress_one (v : View) (hm : 0 < m) : gridProgress v hm 1 = 1 := by
  apply Subtype.ext
  change gridMap hm (localProgress v) 1 = 1
  rw [gridMap_one hm _ (localProgress_join v)]
  have h₁ : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show m - 1 + 1 = m by omega)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [localProgress, h₁, hm']

noncomputable def Tiling.move (T : Tiling m A B) (v : View) : C(I, Plane) :=
  ⟨gridMap T.positive (fun i => displacement v (T.tile i)),
    gridMap_continuous T.positive _ (fun i j _ => by simp)
      (fun i => displacement_continuous v (T.tile i))⟩

noncomputable def gridExtra (v : View) (S : ℝ) (hm : 0 < m) : C(I, ℝ) :=
  ⟨gridMap hm (fun _ => addHeight v S),
    gridMap_continuous hm _ (fun i j _ => by simp) (fun _ => addHeight_continuous v S)⟩

theorem Tiling.move_apply (T : Tiling m A B) (v : View) {i : Fin m} {t : I} (ht : t ∈ gridCell i) :
    T.move v t = displacement v (T.tile i) (gridCoord i t) :=
  gridMap_eq T.positive (fun i => displacement v (T.tile i)) (fun _ _ _ => by simp) ht

theorem gridExtra_apply (v : View) (S : ℝ) (hm : 0 < m) {i : Fin m} {t : I} (ht : t ∈ gridCell i) :
    gridExtra v S hm t = addHeight v S (gridCoord i t) :=
  gridMap_eq hm (fun _ => addHeight v S) (fun _ _ _ => by simp) ht

theorem Tiling.refine_walk_apply (T : Tiling m A B) (v : View) (t : I) :
    T.refine.walk v t = T.walk v (gridProgress v T.positive t) + T.move v t := by
  obtain ⟨k,hk⟩ := grid_cover T.refine.positive t
  have hi := gridCell_refine hk
  rw [T.refine.walk_apply v hk, T.walk_apply v (gridProgress_stays v T.positive hi),
    T.move_apply v hi, gridProgress_coord v T.positive hi, gridCoord_refine]
  exact tile_refine_walk v (T.tile (outerIndex k)) (innerIndex k) hk

noncomputable def hold (v : View) (u : ℝ) : ℝ :=
  match v with
  | .legs => clip (1/2) (2*u-1/4) + clip (1/2) (2*u-5/4)
  | .diagonal => clip 1 (2*u-1/2)

theorem hold_monotone (v : View) : Monotone (hold v) := by
  intro s t hst
  cases v
  · exact add_le_add (clip_monotone _ (by linarith)) (clip_monotone _ (by linarith))
  · exact clip_monotone _ (by linarith)

theorem progress_add_hold (v : View) {u : ℝ} (hu : u ∈ (I : Set ℝ)) :
    progress v u + hold v u = 2*u := by
  obtain ⟨hu0,hu1⟩ := hu
  change 0 ≤ u at hu0
  change u ≤ 1 at hu1
  cases v
  · have h : u ≤ 1/8 ∨ (1/8 ≤ u ∧ u ≤ 3/8) ∨ (3/8 ≤ u ∧ u ≤ 5/8) ∨
        (5/8 ≤ u ∧ u ≤ 7/8) ∨ 7/8 ≤ u := by
      rcases le_total u (1/8) with h | h
      · exact Or.inl h
      rcases le_total u (3/8) with h' | h'
      · exact Or.inr (Or.inl ⟨h,h'⟩)
      rcases le_total u (5/8) with h'' | h''
      · exact Or.inr (Or.inr (Or.inl ⟨h',h''⟩))
      rcases le_total u (7/8) with h''' | h'''
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h'',h'''⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr h''')))
    simp only [progress, hold]
    rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | h
    · rw [clip_middle (by linarith) (by linarith), clip_zero (by linarith), clip_zero (by linarith),
        clip_zero (by linarith), clip_zero (by linarith)]
      ring
    · rw [clip_full (by norm_num) (by linarith), clip_zero (by linarith), clip_zero (by linarith),
        clip_middle (by linarith) (by linarith), clip_zero (by linarith)]
      ring
    · rw [clip_full (by norm_num) (by linarith), clip_middle (by linarith) (by linarith),
        clip_zero (by linarith), clip_full (by norm_num) (by linarith), clip_zero (by linarith)]
      ring
    · rw [clip_full (by norm_num) (by linarith), clip_full (by norm_num) (by linarith),
        clip_zero (by linarith), clip_full (by norm_num) (by linarith),
        clip_middle (by linarith) (by linarith)]
      ring
    · rw [clip_full (by norm_num) (by linarith), clip_full (by norm_num) (by linarith),
        clip_middle (by linarith) (by linarith), clip_full (by norm_num) (by linarith),
        clip_full (by norm_num) (by linarith)]
      ring
  · simp only [progress, hold]
    rcases le_total u (1/4) with h | h
    · rw [clip_middle (by linarith) (by linarith), clip_zero (by linarith), clip_zero (by linarith)]
      ring
    · rcases le_total u (3/4) with h' | h'
      · rw [clip_full (by norm_num) (by linarith), clip_zero (by linarith),
          clip_middle (by linarith) (by linarith)]
        ring
      · rw [clip_full (by norm_num) (by linarith), clip_middle (by linarith) (by linarith),
          clip_full (by norm_num) (by linarith)]
        ring

theorem hold_mem (v : View) {u : ℝ} (hu : u ∈ (I : Set ℝ)) : hold v u ∈ (I : Set ℝ) := by
  have h₀ := progress_add_hold v (u := 0) ⟨by norm_num,by norm_num⟩
  have h₁ := progress_add_hold v (u := 1) ⟨by norm_num,by norm_num⟩
  rw [progress_zero] at h₀
  rw [progress_one] at h₁
  exact ⟨by linarith [hold_monotone v hu.1], by linarith [hold_monotone v hu.2]⟩

theorem gridProgress_lip (v : View) (hm : 0 < m) : LipschitzWith 2 (gridProgress v hm) := by
  apply LipschitzWith.of_dist_le_mul
  have hmain : ∀ s t : I, s ≤ t →
      (gridProgressReal v hm t - gridProgressReal v hm s) ≤ 2 * ((t : ℝ) - (s : ℝ)) := by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hst
    · ring_nf; exact le_rfl
    obtain ⟨i,hi⟩ := grid_cover hm s
    obtain ⟨j,hj⟩ := grid_cover hm t
    rw [gridProgressReal_apply v hm hi, gridProgressReal_apply v hm hj, localProgress, localProgress]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hsI := progress_add_hold v hi
    have htI := progress_add_hold v hj
    have hc : (i.val : ℝ) + hold v (gridCoord i s) ≤ (j.val : ℝ) + hold v (gridCoord j t) := by
      rcases (gridCell_order hi hj hst).eq_or_lt with rfl | hij
      · exact add_le_add_right (hold_monotone v
          (sub_le_sub_right (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst.le) hm'.le) _)) _
      · have h₁ : (i.val : ℝ) + 1 ≤ j.val := by
          exact_mod_cast (show i.val + 1 ≤ j.val from hij)
        linarith [(hold_mem v hi).2,(hold_mem v hj).1]
    rw [← sub_div, div_le_iff₀ hm']
    unfold gridCoord at hsI htI hc ⊢
    linarith
  intro s t
  rcases le_total s t with hst | hts
  · have hs := gridProgress_monotone v hm hst
    change gridProgressReal v hm s ≤ gridProgressReal v hm t at hs
    change |gridProgressReal v hm s - gridProgressReal v hm t| ≤ 2 * |(s : ℝ) - (t : ℝ)|
    rw [abs_sub_comm (gridProgressReal v hm s), abs_of_nonneg (sub_nonneg.mpr hs),
      abs_sub_comm (s : ℝ), abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
    exact hmain s t hst
  · have hs := gridProgress_monotone v hm hts
    change gridProgressReal v hm t ≤ gridProgressReal v hm s at hs
    change |gridProgressReal v hm s - gridProgressReal v hm t| ≤ 2 * |(s : ℝ) - (t : ℝ)|
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from hts))]
    exact hmain t s hts

theorem gridProgress_close (v : View) (hm : 0 < m) (t : I) :
    dist (gridProgress v hm t) t ≤ (1 : ℝ) / m := by
  obtain ⟨i,hi⟩ := grid_cover hm t
  change |gridProgressReal v hm t - (t : ℝ)| ≤ _
  rw [gridProgressReal_apply v hm hi, localProgress]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₁ : (t : ℝ) = ((i.val : ℝ) + gridCoord i t) / m := by
    rw [gridCoord, eq_div_iff hm'.ne']
    ring
  conv_lhs => rw [h₁]
  rw [← sub_div, abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm']
  have hu := progress_mem v hi
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, hu.1, hu.2]

theorem extra_lip_local (v : View) {S : ℝ} (hS : 0 ≤ S) :
    LipschitzWith ⟨8*S, by positivity⟩ (addHeight v S) := by
  have lin (a b : ℝ) (K : ℝ≥0) (hK : |a| ≤ K) :
      LipschitzWith K (fun u : ℝ => a*u+b) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show a*x+b-(a*y+b) = a*(x-y) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
  have l : LipschitzWith 8 leftExcursion := by
    unfold leftExcursion
    simpa only [max_self] using ((LipschitzWith.const 0).weaken (by norm_num : (0 : ℝ≥0) ≤ 8) |>.max <|
      (by simpa [sub_eq_add_neg] using lin 8 (-1) 8 (by norm_num) :
        LipschitzWith 8 (fun x : ℝ => 8*x-1)).min
      (by simpa [sub_eq_add_neg, add_comm, neg_mul] using lin (-8) 3 8 (by norm_num) :
        LipschitzWith 8 (fun x : ℝ => 3-8*x)))
  have r : LipschitzWith 8 rightExcursion := by
    unfold rightExcursion
    simpa only [max_self] using ((LipschitzWith.const 0).weaken (by norm_num : (0 : ℝ≥0) ≤ 8) |>.max <|
      (by simpa [sub_eq_add_neg] using lin 8 (-5) 8 (by norm_num) :
        LipschitzWith 8 (fun x : ℝ => 8*x-5)).min
      (by simpa [sub_eq_add_neg, add_comm, neg_mul] using lin (-8) 7 8 (by norm_num) :
        LipschitzWith 8 (fun x : ℝ => 7-8*x)))
  have v₀ : LipschitzWith 4 midExcursion := by
    unfold midExcursion
    simpa only [max_self] using ((LipschitzWith.const 0).weaken (by norm_num : (0 : ℝ≥0) ≤ 4) |>.max <|
      (by simpa [sub_eq_add_neg] using lin 4 (-1) 4 (by norm_num) :
        LipschitzWith 4 (fun x : ℝ => 4*x-1)).min
      (by simpa [sub_eq_add_neg, add_comm, neg_mul] using lin (-4) 3 4 (by norm_num) :
        LipschitzWith 4 (fun x : ℝ => 3-4*x)))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  change |addHeight v S x - addHeight v S y| ≤ 8*S*|x-y|
  cases v
  · have hl := l.dist_le_mul x y
    have hr := r.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_ofNat] at hl hr
    unfold addHeight
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S/2)]
    rw [show leftExcursion x + rightExcursion x - (leftExcursion y + rightExcursion y) =
      (leftExcursion x - leftExcursion y) + (rightExcursion x - rightExcursion y) by ring]
    exact (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans (by nlinarith)
  · have hv := v₀.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_ofNat] at hv
    unfold addHeight
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S/2)]
    nlinarith [abs_nonneg (x-y)]

theorem addHeight_zero_outside (v : View) (S : ℝ) {u : ℝ}
    (hu : u ≤ 0 ∨ 1 ≤ u) : addHeight v S u = 0 := by
  cases v <;> rcases hu with hu | hu
  · simp [addHeight, leftExcursion_zero_of_le (by linarith : u ≤ 1/8),
      rightExcursion_zero_of_le (by linarith : u ≤ 5/8)]
  · simp [addHeight, leftExcursion_zero_of_ge (by linarith : 3/8 ≤ u),
      rightExcursion_zero_of_ge (by linarith : 7/8 ≤ u)]
  · simp [addHeight, midExcursion_zero_of_le (by linarith : u ≤ 1/4)]
  · simp [addHeight, midExcursion_zero_of_ge (by linarith : 3/4 ≤ u)]

theorem gridExtra_nonnegative (v : View) (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S) (t : I) :
    0 ≤ gridExtra v S hm t := by
  obtain ⟨i,hi⟩ := grid_cover hm t
  rw [gridExtra_apply v S hm hi]
  exact addHeight_nonnegative v hS _

theorem gridExtra_le (v : View) (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S) (t : I) :
    gridExtra v S hm t ≤ S / 2 := by
  obtain ⟨i,hi⟩ := grid_cover hm t
  rw [gridExtra_apply v S hm hi]
  exact addHeight_le_half v hS _

theorem gridExtra_dominates (v : View) (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S) (i : Fin m) (t : I) :
    addHeight v S (gridCoord i t) ≤ gridExtra v S hm t := by
  by_cases ht : t ∈ gridCell i
  · rw [gridExtra_apply v S hm ht]
  · change ¬ (0 ≤ gridCoord i t ∧ gridCoord i t ≤ 1) at ht
    push Not at ht
    rw [addHeight_zero_outside v S (by
      by_cases h0 : 0 ≤ gridCoord i t
      · exact Or.inr (ht h0).le
      · exact Or.inl (le_of_not_ge h0))]
    exact gridExtra_nonnegative v hm hS t

theorem gridExtra_lip (v : View) (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S) :
    LipschitzWith ⟨8*S*m, by positivity⟩ (gridExtra v S hm) := by
  apply LipschitzWith.of_dist_le_mul
  have hd (s t : I) : gridExtra v S hm s - gridExtra v S hm t ≤ 8*S*m * |(s : ℝ)-(t : ℝ)| := by
    obtain ⟨i,hi⟩ := grid_cover hm s
    have ht := gridExtra_dominates v hm hS i t
    have hL := (extra_lip_local v hS).dist_le_mul (gridCoord i s) (gridCoord i t)
    simp only [Real.dist_eq, gridCoord] at hL
    change _ ≤ 8*S * |(m : ℝ)*s-i.val-(m*t-i.val)| at hL
    rw [show (m : ℝ)*s-i.val-(m*t-i.val) = m*((s : ℝ)-(t : ℝ)) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] at hL
    rw [gridExtra_apply v S hm hi]
    unfold gridCoord at ht ⊢
    change _ ≤ 8*S * (m * |(s : ℝ) - (t : ℝ)|) at hL
    linarith [(le_abs_self _).trans hL]
  intro s t
  change |gridExtra v S hm s - gridExtra v S hm t| ≤ 8*S*m * |(s : ℝ)-(t : ℝ)|
  have h := hd t s
  rw [abs_sub_comm (t : ℝ)] at h
  exact abs_le.mpr ⟨by linarith, hd s t⟩

noncomputable def gridTime (hm : 0 < m) (i : Fin m) (u : ℝ) (hu : u ∈ (I : Set ℝ)) : I :=
  ⟨(i.val + u) / m, by
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast (show i.val + 1 ≤ m from i.isLt)
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hm)).2 (by linarith [hu.2])⟩⟩

theorem gridTime_coord (hm : 0 < m) (i : Fin m) (u : ℝ) (hu : u ∈ (I : Set ℝ)) :
    gridCoord i (gridTime hm i u hu) = u := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (m : ℝ) * ((i.val + u) / m) - i.val = u
  field_simp
  <;> ring

theorem gridTime_mem (hm : 0 < m) (i : Fin m) (u : ℝ) (hu : u ∈ (I : Set ℝ)) :
    gridTime hm i u hu ∈ gridCell i := by
  change gridCoord i (gridTime hm i u hu) ∈ (I : Set ℝ)
  rwa [gridTime_coord]

theorem gridCoord_mono (i : Fin m) : Monotone (gridCoord i) := by
  intro s t hst
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst)
    (Nat.cast_nonneg _)) _

theorem gridCoord_strictMono (hm : 0 < m) (i : Fin m) : StrictMono (gridCoord i) := by
  intro s t hst
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (show (s : ℝ) < (t : ℝ) from hst)
    (by exact_mod_cast hm : (0 : ℝ) < m)) _

theorem Tile.norm_finish_bend (T : Tile) : ‖T.finish - T.bend‖ ≤ T.width := by
  rw [← dist_eq_norm, Tile.width, Prod.dist_eq, Prod.dist_eq]
  rcases T with ⟨a,c,d⟩
  cases d <;> simp [Tile.bend, dist_comm (c.1) (a.1), dist_comm (c.2) (a.2),
    max_eq_left, max_eq_right, dist_nonneg] <;> exact le_max_left _ _ <|> exact le_max_right _ _

theorem Tile.norm_start_bend (T : Tile) : ‖T.start - T.bend‖ ≤ T.width := by
  rw [← dist_eq_norm, Tile.width, Prod.dist_eq, Prod.dist_eq]
  rcases T with ⟨a,c,d⟩
  cases d <;> simp [Tile.bend, max_eq_left, max_eq_right, dist_nonneg] <;>
    exact le_max_left _ _ <|> exact le_max_right _ _

theorem Tile.norm_bend_center (T : Tile) : ‖T.bend - T.center‖ = T.width / 2 := by
  rw [← dist_eq_norm, dist_comm, ← Tile.child_width T 1]
  rfl

theorem norm_displacement_le (v : View) (T : Tile) {S : ℝ} (hS : T.width ≤ S) (u : ℝ) :
    ‖displacement v T u‖ ≤ addHeight v S u := by
  have hl : 0 ≤ leftExcursion u := le_max_left _ _
  have hr : 0 ≤ rightExcursion u := le_max_left _ _
  have hm : 0 ≤ midExcursion u := le_max_left _ _
  have hc : |(1/2 : ℝ)| = 1/2 := abs_of_nonneg (by positivity)
  cases v
  · apply (norm_add_le ..).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hr,hc,addHeight]
    have hl' := mul_le_mul_of_nonneg_left (T.norm_finish_bend.trans hS) hl
    have hr' := mul_le_mul_of_nonneg_left (T.norm_start_bend.trans hS) hr
    linarith [mul_le_mul_of_nonneg_right hl' (by norm_num : (0 : ℝ) ≤ 1/2),
      mul_le_mul_of_nonneg_right hr' (by norm_num : (0 : ℝ) ≤ 1/2)]
  · simp only [displacement, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm,
      Tile.norm_bend_center, addHeight]
    exact (mul_le_mul_of_nonneg_left (by linarith : T.width/2 ≤ S/2) hm).trans_eq (mul_comm ..)

theorem hair_pair_bound (a b S : ℝ) (hS : 0 ≤ S) (v : Plane) (hv : ‖v‖ ≤ S/2) :
    dist (a • v) (b • v) ≤ |(S/2)*a - (S/2)*b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ S/2)]
  exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_comm ..)

theorem local_hair (v : View) (T : Tile) {S : ℝ} (hS : 0 ≤ S) (hW : T.width ≤ S)
    {u : ℝ} (hu : 0 < addHeight v S u) :
    ∃ a b : ℝ, a ∈ (I : Set ℝ) ∧ b ∈ (I : Set ℝ) ∧ u ∈ Ioo a b ∧
      addHeight v S a = 0 ∧ addHeight v S b = 0 ∧
      (∀ t ∈ Icc a b, progress v t = progress v u) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        dist (displacement v T s) (displacement v T t) ≤ |addHeight v S s - addHeight v S t|) := by
  cases v
  · rcases le_total u (1/2) with hu' | hu'
    · have h₁ : 1/8 < u := by
        by_contra! hu''
        simp [addHeight, leftExcursion_zero_of_le hu'',
          rightExcursion_zero_of_le (by linarith : u ≤ 5/8)] at hu
      have h₂ : u < 3/8 := by
        by_contra! hu''
        simp [addHeight, leftExcursion_zero_of_ge hu'',
          rightExcursion_zero_of_le (by linarith : u ≤ 5/8)] at hu
      refine ⟨1/8,3/8,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,
        ⟨h₁,h₂⟩, ?_, ?_, ?_, ?_⟩
      · norm_num [addHeight, leftExcursion, rightExcursion, max_def, min_def]
      · norm_num [addHeight, leftExcursion, rightExcursion, max_def, min_def]
      · intro t ht
        rw [progress_left_hair ht.1 ht.2, progress_left_hair h₁.le h₂.le]
      · intro s hs t ht
        have hs' : rightExcursion s = 0 := rightExcursion_zero_of_le (by linarith [hs.2])
        have ht' : rightExcursion t = 0 := rightExcursion_zero_of_le (by linarith [ht.2])
        simp only [displacement, addHeight, hs', ht', zero_smul, add_zero]
        apply hair_pair_bound _ _ S hS
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ))]
        linarith [T.norm_finish_bend]
    · have h₁ : 5/8 < u := by
        by_contra! hu''
        simp [addHeight, leftExcursion_zero_of_ge (by linarith : 3/8 ≤ u),
          rightExcursion_zero_of_le hu''] at hu
      have h₂ : u < 7/8 := by
        by_contra! hu''
        simp [addHeight, leftExcursion_zero_of_ge (by linarith : 3/8 ≤ u),
          rightExcursion_zero_of_ge hu''] at hu
      refine ⟨5/8,7/8,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,
        ⟨h₁,h₂⟩, ?_, ?_, ?_, ?_⟩
      · norm_num [addHeight, leftExcursion, rightExcursion, max_def, min_def]
      · norm_num [addHeight, leftExcursion, rightExcursion, max_def, min_def]
      · intro t ht
        rw [progress_right_hair ht.1 ht.2, progress_right_hair h₁.le h₂.le]
      · intro s hs t ht
        have hs' : leftExcursion s = 0 := leftExcursion_zero_of_ge (by linarith [hs.1])
        have ht' : leftExcursion t = 0 := leftExcursion_zero_of_ge (by linarith [ht.1])
        simp only [displacement, addHeight, hs', ht', zero_smul, zero_add]
        apply hair_pair_bound _ _ S hS
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ))]
        linarith [T.norm_start_bend]
  · have h₁ : 1/4 < u := by
      by_contra! hu'
      simp [addHeight, midExcursion_zero_of_le hu'] at hu
    have h₂ : u < 3/4 := by
      by_contra! hu'
      simp [addHeight, midExcursion_zero_of_ge hu'] at hu
    refine ⟨1/4,3/4,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,
      ⟨h₁,h₂⟩, ?_, ?_, ?_, ?_⟩
    · norm_num [addHeight, midExcursion, max_def, min_def]
    · norm_num [addHeight, midExcursion, max_def, min_def]
    · intro t ht
      rw [progress_mid_hair ht.1 ht.2, progress_mid_hair h₁.le h₂.le]
    · intro s _ t _
      exact hair_pair_bound _ _ S hS _ (T.norm_bend_center ▸ (by linarith : T.width/2 ≤ S/2))

theorem Tiling.move_bound (T : Tiling m A B) (v : View) {S : ℝ}
    (hW : ∀ i, (T.tile i).width ≤ S) (t : I) :
    ‖T.move v t‖ ≤ gridExtra v S T.positive t := by
  obtain ⟨i,hi⟩ := grid_cover T.positive t
  rw [T.move_apply v hi, gridExtra_apply v S T.positive hi]
  exact norm_displacement_le v _ (hW i) _

theorem Tiling.hair (T : Tiling m A B) (v : View) {S : ℝ} (hS : 0 ≤ S)
    (hW : ∀ i, (T.tile i).width ≤ S)
    {u : I} (hu : 0 < gridExtra v S T.positive u) :
    ∃ a b : I, u ∈ Ioo a b ∧ gridExtra v S T.positive a = 0 ∧
      gridExtra v S T.positive b = 0 ∧
      (∀ t ∈ Icc a b, gridProgress v T.positive t = gridProgress v T.positive u) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        dist (T.move v s) (T.move v t) ≤
          |gridExtra v S T.positive s - gridExtra v S T.positive t|) := by
  obtain ⟨i,hi⟩ := grid_cover T.positive u
  rw [gridExtra_apply v S T.positive hi] at hu
  obtain ⟨a,b,ha,hb,hu,ha0,hb0,hflat,hpair⟩ := local_hair v (T.tile i) hS (hW i) hu
  let a' := gridTime T.positive i a ha
  let b' := gridTime T.positive i b hb
  have ha' : gridCoord i a' = a := gridTime_coord .. 
  have hb' : gridCoord i b' = b := gridTime_coord ..
  have hac : a' ∈ gridCell i := gridTime_mem ..
  have hbc : b' ∈ gridCell i := gridTime_mem ..
  have hm := gridCoord_strictMono T.positive i
  have hcoords (t : I) (ht : t ∈ Icc a' b') : gridCoord i t ∈ Icc a b :=
    ⟨ha' ▸ hm.monotone ht.1, hb' ▸ hm.monotone ht.2⟩
  have htcell (t : I) (ht : t ∈ Icc a' b') : t ∈ gridCell i :=
    ⟨ha.1.trans (hcoords t ht).1, (hcoords t ht).2.trans hb.2⟩
  refine ⟨a', b', ⟨hm.lt_iff_lt.mp (ha' ▸ hu.1), hm.lt_iff_lt.mp (hb' ▸ hu.2)⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [gridExtra_apply v S T.positive hac, ha', ha0]
  · rw [gridExtra_apply v S T.positive hbc, hb', hb0]
  · intro t ht
    apply Subtype.ext
    change gridProgressReal v T.positive t = gridProgressReal v T.positive u
    rw [gridProgressReal_apply v T.positive (htcell t ht),
      gridProgressReal_apply v T.positive hi, localProgress, localProgress, hflat _ (hcoords t ht)]
  · intro s hs t ht
    rw [T.move_apply v (htcell s hs), T.move_apply v (htcell t ht),
      gridExtra_apply v S T.positive (htcell s hs), gridExtra_apply v S T.positive (htcell t ht)]
    exact hpair _ (hcoords s hs) _ (hcoords t ht)

end OMA.X_mo_265883

namespace OMA.X_mo_265883

noncomputable def leftTime (t : I) : I :=
  ⟨(t : ℝ)/2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

noncomputable def rightTime (t : I) : I :=
  ⟨((t : ℝ)+1)/2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

noncomputable def halfway : I := leftTime 1

theorem rightTime_zero : rightTime 0 = halfway := by
  apply Subtype.ext
  simp only [rightTime,leftTime,halfway,zero_coe,one_coe]
  ring

theorem leftTime_zero : leftTime 0 = 0 := by
  apply Subtype.ext
  simp [leftTime,zero_coe]

theorem rightTime_one : rightTime 1 = 1 := by
  apply Subtype.ext
  norm_num [rightTime,one_coe]

theorem leftTime_cont : Continuous leftTime := by unfold leftTime; fun_prop

theorem rightTime_cont : Continuous rightTime := by unfold rightTime; fun_prop

theorem leftTime_le (t : I) : (leftTime t : ℝ) ≤ 1/2 := by
  change (t : ℝ)/2 ≤ 1/2
  linarith [t.property.2]

theorem rightTime_ge (t : I) : 1/2 ≤ (rightTime t : ℝ) := by
  change 1/2 ≤ ((t : ℝ)+1)/2
  linarith [t.property.1]

theorem leftTime_mono : StrictMono leftTime := by
  intro s t h
  change (s : ℝ)/2 < (t : ℝ)/2
  exact div_lt_div_of_pos_right h (by norm_num)

theorem rightTime_mono : StrictMono rightTime := by
  intro s t h
  change ((s : ℝ)+1)/2 < ((t : ℝ)+1)/2
  exact div_lt_div_of_pos_right (add_lt_add_left (show (s : ℝ) < (t : ℝ) from h) 1) (by norm_num)

theorem time_cases (t : I) : (∃ s, t = leftTime s) ∨ (∃ s, t = rightTime s) := by
  by_cases h : (t : ℝ) ≤ 1/2
  · refine Or.inl ⟨⟨2*(t : ℝ),⟨by linarith [t.property.1], by linarith⟩⟩, ?_⟩
    apply Subtype.ext
    change (t : ℝ) = 2*(t : ℝ)/2
    ring
  · refine Or.inr ⟨⟨2*(t : ℝ)-1,⟨by linarith, by linarith [t.property.2]⟩⟩, ?_⟩
    apply Subtype.ext
    change (t : ℝ) = (2*(t : ℝ)-1+1)/2
    ring

theorem leftTime_dist (s t : I) : dist (leftTime s) (leftTime t) = dist s t / 2 := by
  change |(s : ℝ)/2-(t : ℝ)/2| = |(s : ℝ)-(t : ℝ)| / 2
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem rightTime_dist (s t : I) : dist (rightTime s) (rightTime t) = dist s t / 2 := by
  change |((s : ℝ)+1)/2-((t : ℝ)+1)/2| = |(s : ℝ)-(t : ℝ)| / 2
  rw [show ((s : ℝ)+1)/2-((t : ℝ)+1)/2 = ((s : ℝ)-(t : ℝ))/2 by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem dist_add_between {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    dist a b + dist b c = dist a c := by
  change |(a : ℝ)-(b : ℝ)| + |(b : ℝ)-(c : ℝ)| = |(a : ℝ)-(c : ℝ)|
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hbc' : (b : ℝ) ≤ (c : ℝ) := hbc
  rw [abs_of_nonpos (sub_nonpos.mpr hab'), abs_of_nonpos (sub_nonpos.mpr hbc'),
    abs_of_nonpos (sub_nonpos.mpr (hab'.trans hbc'))]
  ring

theorem trans_leftTime {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (t : I) : p.trans q (leftTime t) = p t := by
  rw [Path.trans_apply, dif_pos (leftTime_le t)]
  congr 1
  apply Subtype.ext
  change 2*((t : ℝ)/2) = (t : ℝ)
  ring

theorem trans_rightTime {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (t : I) : p.trans q (rightTime t) = q t := by
  by_cases ht : t = 0
  · subst t
    rw [rightTime_zero, halfway, trans_leftTime, Path.target, Path.source]
  · have ht' : (0 : ℝ) < (t : ℝ) := by
      exact lt_of_le_of_ne t.property.1 (fun h => ht ((Subtype.ext h).symm))
    rw [Path.trans_apply, dif_neg (by
      change ¬ ((t : ℝ)+1)/2 ≤ 1/2
      linarith)]
    congr 1
    apply Subtype.ext
    change 2*(((t : ℝ)+1)/2)-1 = (t : ℝ)
    ring

def asPath {X : Type*} [TopologicalSpace X] (f : C(I,X)) : Path (f 0) (f 1) :=
  ⟨f,rfl,rfl⟩

noncomputable def join {X : Type*} [TopologicalSpace X] (f g : C(I,X)) (h : f 1 = g 0) : C(I,X) :=
  ((asPath f).trans ((asPath g).cast h rfl)).toContinuousMap

@[simp] theorem join_left {X : Type*} [TopologicalSpace X] (f g : C(I,X))
    (h : f 1 = g 0) (t : I) : join f g h (leftTime t) = f t :=
  trans_leftTime _ _ t

@[simp] theorem join_right {X : Type*} [TopologicalSpace X] (f g : C(I,X))
    (h : f 1 = g 0) (t : I) : join f g h (rightTime t) = g t :=
  trans_rightTime _ _ t

theorem join_lip {X : Type*} [MetricSpace X] {f g : C(I,X)} (h : f 1 = g 0)
    {L : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith L g) :
    LipschitzWith (2 * L) (join f g h) := by
  apply LipschitzWith.of_dist_le_mul
  have J₁ (s t : I) : dist (join f g h (leftTime s)) (join f g h (leftTime t)) ≤
      (2 * L : ℝ≥0) * dist (leftTime s) (leftTime t) := by
    rw [join_left, join_left,leftTime_dist]
    push_cast
    linarith [hf.dist_le_mul s t]
  have J₂ (s t : I) : dist (join f g h (rightTime s)) (join f g h (rightTime t)) ≤
      (2 * L : ℝ≥0) * dist (rightTime s) (rightTime t) := by
    rw [join_right, join_right,rightTime_dist]
    push_cast
    linarith [hg.dist_le_mul s t]
  have J₃ (s t : I) : dist (join f g h (leftTime s)) (join f g h (rightTime t)) ≤
      (2 * L : ℝ≥0) * dist (leftTime s) (rightTime t) := by
    have h₁ : leftTime s ≤ halfway := leftTime_mono.monotone s.property.2
    have h₂ : halfway ≤ rightTime t := rightTime_zero ▸ rightTime_mono.monotone t.property.1
    have hd : dist (leftTime s) halfway + dist halfway (rightTime t) =
        dist (leftTime s) (rightTime t) := dist_add_between h₁ h₂
    have hs := J₁ s 1
    have ht := J₂ 0 t
    change dist _ (join f g h halfway) ≤ (2*L : ℝ≥0)*dist (leftTime s) halfway at hs
    rw [rightTime_zero] at ht
    have hD := dist_triangle (join f g h (leftTime s)) (join f g h halfway)
      (join f g h (rightTime t))
    calc
      _ ≤ _ := hD
      _ ≤ (2*L : ℝ≥0)*dist (leftTime s) halfway +
          (2*L : ℝ≥0)*dist halfway (rightTime t) := add_le_add hs ht
      _ = _ := by rw [← mul_add, hd]
  intro s t
  rcases time_cases s with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
    rcases time_cases t with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact J₁ s t
  · exact J₃ s t
  · rw [dist_comm (join f g h (rightTime s)), dist_comm (rightTime s)]
    exact J₃ t s
  · exact J₂ s t

noncomputable def cLeft : C(I,I) := ⟨leftTime,leftTime_cont⟩

noncomputable def cRight : C(I,I) := ⟨rightTime,rightTime_cont⟩

noncomputable def extendTime (r : C(I,I)) (hr : r 1 = 1) : C(I,I) :=
  join (cLeft.comp r) cRight (by
    change leftTime (r 1) = rightTime 0
    rw [hr,rightTime_zero]
    rfl)

theorem extendTime_monotone (r : C(I,I)) (hr : r 1 = 1) (hm : Monotone r) :
    Monotone (extendTime r hr) := by
  intro s t hst
  rcases time_cases s with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
    rcases time_cases t with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;>
    simp only [extendTime,join_left,join_right,ContinuousMap.comp_apply]
  · exact leftTime_mono.monotone (hm (leftTime_mono.le_iff_le.mp hst))
  · exact (leftTime_le (r s)).trans (rightTime_ge t)
  · change rightTime s ≤ leftTime (r t)
    have h₁ : rightTime s = leftTime t := le_antisymm hst
      ((leftTime_le t).trans (rightTime_ge s))
    rw [h₁]
    have ht : t = 1 := by
      apply Subtype.ext
      have ha := leftTime_le t
      have hb := rightTime_ge s
      rw [h₁] at hb
      change 1/2 ≤ (t : ℝ)/2 at hb
      linarith [t.property.2, one_coe]
    rw [ht,hr]
  · exact hst

theorem extendTime_lip (r : C(I,I)) (hr : r 1 = 1) (hm : LipschitzWith 2 r) :
    LipschitzWith 2 (extendTime r hr) := by
  have left : LipschitzWith (1/2) leftTime := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [leftTime_dist]
    change dist s t / 2 ≤ (1/2 : ℝ)*dist s t
    linarith
  have right : LipschitzWith 1 cRight := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (rightTime s) (rightTime t) ≤ _
    rw [rightTime_dist,NNReal.coe_one,one_mul]
    linarith [dist_nonneg (x := s) (y := t)]
  have hl : LipschitzWith 1 (cLeft.comp r) := by
    change LipschitzWith 1 (leftTime ∘ r)
    simpa using left.comp hm
  simpa [extendTime] using join_lip _ hl right

@[simp] theorem extendTime_left (r : C(I,I)) (hr : r 1 = 1) (t : I) :
    extendTime r hr (leftTime t) = leftTime (r t) := join_left _ _ _ t

@[simp] theorem extendTime_right (r : C(I,I)) (hr : r 1 = 1) (t : I) :
    extendTime r hr (rightTime t) = rightTime t := join_right _ _ _ t

noncomputable def extendZero {X : Type*} [TopologicalSpace X] [Zero X]
    (f : C(I,X)) (hf : f 1 = 0) : C(I,X) :=
  join f (ContinuousMap.const I 0) hf

@[simp] theorem extendZero_left {X : Type*} [TopologicalSpace X] [Zero X]
    (f : C(I,X)) (hf : f 1 = 0) (t : I) : extendZero f hf (leftTime t) = f t :=
  join_left f (ContinuousMap.const I 0) hf t

@[simp] theorem extendZero_right {X : Type*} [TopologicalSpace X] [Zero X]
    (f : C(I,X)) (hf : f 1 = 0) (t : I) : extendZero f hf (rightTime t) = 0 :=
  join_right f (ContinuousMap.const I 0) hf t

theorem extendZero_lip {X : Type*} [MetricSpace X] [Zero X]
    (f : C(I,X)) (hf : f 1 = 0) {L : ℝ≥0} (hl : LipschitzWith L f) :
    LipschitzWith (2*L) (extendZero f hf) :=
  join_lip hf hl ((LipschitzWith.const 0).weaken zero_le)

end OMA.X_mo_265883

namespace OMA.X_mo_265883

noncomputable def rectangle (T : Tile) : Set Plane :=
  uIcc T.start.1 T.finish.1 ×ˢ uIcc T.start.2 T.finish.2

theorem Tile.start_mem (T : Tile) : T.start ∈ rectangle T :=
  ⟨left_mem_uIcc,left_mem_uIcc⟩

theorem Tile.finish_mem (T : Tile) : T.finish ∈ rectangle T :=
  ⟨right_mem_uIcc,right_mem_uIcc⟩

theorem Tile.bend_mem (T : Tile) : T.bend ∈ rectangle T := by
  rcases T with ⟨a,b,d⟩
  cases d
  · exact ⟨right_mem_uIcc,left_mem_uIcc⟩
  · exact ⟨left_mem_uIcc,right_mem_uIcc⟩

theorem rectangle_convex (T : Tile) : Convex ℝ (rectangle T) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem Tile.center_mem (T : Tile) : T.center ∈ rectangle T := by
  have h := (rectangle_convex T).lineMap_mem T.start_mem T.finish_mem
    (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  convert h using 1
  rw [Tile.center,midpoint,AffineMap.lineMap_apply_module,smul_add,
    show (1 : ℝ) - 1/2 = 1/2 by ring]

theorem Tile.child_rect (T : Tile) (j : Fin 4) : rectangle (T.child j) ⊆ rectangle T := by
  have hstart : (T.child j).start ∈ rectangle T := by
    fin_cases j
    · exact T.start_mem
    · exact T.center_mem
    · exact T.bend_mem
    · exact T.center_mem
  have hfinish : (T.child j).finish ∈ rectangle T := by
    fin_cases j
    · exact T.center_mem
    · exact T.bend_mem
    · exact T.center_mem
    · exact T.finish_mem
  exact prod_mono (uIcc_subset_uIcc hstart.1 hfinish.1) (uIcc_subset_uIcc hstart.2 hfinish.2)

theorem Tile.walk_mem (v : View) (T : Tile) {u : ℝ} (hu : u ∈ (I : Set ℝ)) :
    T.walk v u ∈ rectangle T := by
  have hc := rectangle_convex T
  have h₀ := hu.1
  have h₁ := hu.2
  change 0 ≤ u at h₀
  change u ≤ 1 at h₁
  cases v
  · rcases le_total u (1/2) with ht | ht
    · rw [Tile.walk,min_eq_left (by linarith),max_eq_right (by linarith),zero_smul,add_zero,
        add_comm,← AffineMap.lineMap_apply_module']
      exact hc.lineMap_mem T.start_mem T.bend_mem ⟨by linarith,by linarith⟩
    · have hp : T.start + (1 : ℝ) • (T.bend - T.start) = T.bend := by simp
      rw [Tile.walk,min_eq_right (by linarith),max_eq_left (by linarith),hp,
        add_comm,← AffineMap.lineMap_apply_module']
      exact hc.lineMap_mem T.bend_mem T.finish_mem ⟨by linarith,by linarith⟩
  · rw [Tile.walk,add_comm,← AffineMap.lineMap_apply_module']
    exact hc.lineMap_mem T.start_mem T.finish_mem hu

theorem Tile.dist_in_rectangle (T : Tile) {p q : Plane}
    (hp : p ∈ rectangle T) (hq : q ∈ rectangle T) : dist p q ≤ T.width := by
  rw [Tile.width,Prod.dist_eq,Prod.dist_eq]
  simp only [Real.dist_eq]
  exact max_le_max
    (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hq.1 hp.1) |>.trans_eq (abs_sub_comm ..))
    (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hq.2 hp.2) |>.trans_eq (abs_sub_comm ..))

noncomputable def triangle : Tile := ⟨(0,0),(1,1),true⟩

theorem triangle_width : triangle.width = 1 := by
  norm_num [Tile.width,triangle,Prod.dist_eq,Real.dist_eq]

abbrev cells : ℕ → ℕ
  | 0 => 1
  | n+1 => 4 * cells n

theorem cells_eq (n : ℕ) : cells n = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cells,ih,pow_succ']

noncomputable def tiles : (n : ℕ) → Tiling (cells n) triangle.start triangle.finish
  | 0 => ⟨fun _ => triangle,by decide,rfl,rfl,fun i j h => by have hj := j.isLt; change j.val < 1 at hj; omega⟩
  | n+1 => (tiles n).refine

noncomputable def stepWidth (n : ℕ) : ℝ := (1/2)^n

theorem stepWidth_pos (n : ℕ) : 0 < stepWidth n := by unfold stepWidth; positivity

theorem tiles_width (n : ℕ) : ∀ i, ((tiles n).tile i).width ≤ stepWidth n := by
  induction n with
  | zero =>
    intro i
    change triangle.width ≤ (1/2)^0
    rw [triangle_width,pow_zero]
  | succ n ih =>
    intro i
    change ((tiles n).refine.tile i).width ≤ _
    have h := (tiles n).width_refine ih i
    simpa only [stepWidth,pow_succ,mul_one_div] using h

noncomputable def polygon (v : View) (n : ℕ) : Path triangle.start triangle.finish :=
  (tiles n).walk v

noncomputable def basePolygon (v : View) : Path triangle.start triangle.finish :=
  ⟨⟨fun t => triangle.walk v t,(triangle.walk_continuous v).comp continuous_subtype_val⟩,
    triangle.walk_zero v,triangle.walk_one v⟩

theorem polygon_zero (v : View) : polygon v 0 = basePolygon v := by
  apply Path.ext
  funext t
  let i : Fin (cells 0) := ⟨0, by decide⟩
  have hc : gridCoord i t = (t : ℝ) := by
    norm_num [gridCoord,i,cells]
  have hi : t ∈ gridCell i := by
    change gridCoord i t ∈ (I : Set ℝ)
    rw [hc]
    exact t.property
  change (tiles 0).walk v t = triangle.walk v t
  rw [Tiling.walk_apply _ _ hi,hc]
  rfl

theorem polygon_dist_bound (v : View) (n : ℕ) (t : I) :
    dist (polygon v (n+1) t) (polygon v n t) ≤ stepWidth n := by
  obtain ⟨k,hk⟩ := grid_cover (tiles (n+1)).positive t
  have hi := gridCell_refine hk
  let T := (tiles n).tile (outerIndex k)
  change dist ((tiles n).refine.walk v t) ((tiles n).walk v t) ≤ _
  rw [Tiling.walk_apply _ _ hk,Tiling.walk_apply _ _ hi]
  exact (T.dist_in_rectangle (T.child_rect _ (Tile.walk_mem v _ hk))
    (Tile.walk_mem v _ hi)).trans (tiles_width n _)

theorem views_dist_bound (n : ℕ) (t : I) :
    dist (polygon .legs n t) (polygon .diagonal n t) ≤ stepWidth n := by
  obtain ⟨i,hi⟩ := grid_cover (tiles n).positive t
  change dist ((tiles n).walk .legs t) ((tiles n).walk .diagonal t) ≤ _
  rw [Tiling.walk_apply _ _ hi,Tiling.walk_apply _ _ hi]
  exact ((tiles n).tile i).dist_in_rectangle (Tile.walk_mem _ _ hi) (Tile.walk_mem _ _ hi)
    |>.trans (tiles_width n _)

theorem polygon_limits :
    ∃ p : Path triangle.start triangle.finish, ∀ v : View,
      Tendsto (fun n => (polygon v n).toContinuousMap) atTop (𝓝 p.toContinuousMap) := by
  have hc (v : View) : CauchySeq (fun n => (polygon v n).toContinuousMap) := by
    apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
    intro n
    rw [one_mul, ContinuousMap.dist_le_iff_of_nonempty]
    intro t
    rw [dist_comm]
    exact polygon_dist_bound v n t
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (hc .legs)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (hc .diagonal)
  have hdist (n : ℕ) : dist (polygon .legs n).toContinuousMap
      (polygon .diagonal n).toContinuousMap ≤ stepWidth n :=
    ContinuousMap.dist_le_iff_of_nonempty.mpr (views_dist_bound n)
  have hzero : Tendsto stepWidth atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpq : p = q := dist_eq_zero.mp <| le_antisymm
    (le_of_tendsto_of_tendsto (hp.dist hq) hzero (Eventually.of_forall hdist)) dist_nonneg
  have hpoint (t : I) : Tendsto (fun n => polygon .legs n t) atTop (𝓝 (p t)) :=
    (continuous_eval_const t).tendsto p |>.comp hp
  have h0 : p 0 = triangle.start := tendsto_nhds_unique (hpoint 0)
    (by simpa only [Path.source] using (tendsto_const_nhds (f := atTop) (x := triangle.start)))
  have h1 : p 1 = triangle.finish := tendsto_nhds_unique (hpoint 1)
    (by simpa only [Path.target] using (tendsto_const_nhds (f := atTop) (x := triangle.finish)))
  refine ⟨⟨p,h0,h1⟩,?_⟩
  intro v
  cases v
  · exact hp
  · exact hpq ▸ hq

end OMA.X_mo_265883

namespace OMA.X_mo_265883

theorem basePolygon_legs (t : I) :
    basePolygon .legs t = (max (2*(t:ℝ)-1) 0,min (2*(t:ℝ)) 1) := by
  change triangle.walk .legs t = _
  simp [Tile.walk, triangle, Tile.bend, Prod.ext_iff]

theorem basePolygon_diagonal (t : I) : basePolygon .diagonal t = ((t : ℝ),(t : ℝ)) := by
  change triangle.walk .diagonal t = _
  simp [Tile.walk, triangle, Prod.ext_iff]

theorem twice_lip : LipschitzWith 2 (fun t : I => 2 * (t : ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change |2*(s : ℝ)-2*(t : ℝ)| ≤ 2 * |(s : ℝ)-(t : ℝ)|
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]

theorem basePolygon_lip (v : View) : LipschitzWith 2 (basePolygon v) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  cases v
  · rw [basePolygon_legs,basePolygon_legs,Prod.dist_eq,max_le_iff]
    have h₁ : LipschitzWith 2 (fun t : I => max (2*(t:ℝ)-1) 0) := by
      have hsub : LipschitzWith 2 (fun t : I => 2*(t:ℝ)-1) := by
        simpa only [add_zero,sub_eq_add_neg] using twice_lip.add (LipschitzWith.const (-1))
      simpa using hsub.max (LipschitzWith.const 0)
    have h₂ : LipschitzWith 2 (fun t : I => min (2*(t:ℝ)) 1) := by
      simpa using twice_lip.min (LipschitzWith.const 1)
    exact ⟨h₁.dist_le_mul s t,h₂.dist_le_mul s t⟩
  · rw [basePolygon_diagonal,basePolygon_diagonal,Prod.dist_eq,max_self]
    change dist s t ≤ (2:ℝ)*dist s t
    linarith [dist_nonneg (x := s) (y := t)]

noncomputable def initialHeight : C(I,ℝ) :=
  join ⟨fun t => 2*(t:ℝ), by fun_prop⟩
    ⟨fun t => 2-2*(t:ℝ), by fun_prop⟩ (by norm_num [zero_coe,one_coe])

theorem initialHeight_left (t : I) : initialHeight (leftTime t) = 2*(t:ℝ) :=
  join_left _ _ _ t

theorem initialHeight_right (t : I) : initialHeight (rightTime t) = 2-2*(t:ℝ) :=
  join_right _ _ _ t

theorem initialHeight_lip : LipschitzWith 4 initialHeight := by
  have hR : LipschitzWith 2 (fun t : I => 2-2*(t:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, show 2-2*(s:ℝ)-(2-2*(t:ℝ)) = 2*(t:ℝ)-2*(s:ℝ) by ring,abs_sub_comm]
    exact twice_lip.dist_le_mul s t
  unfold initialHeight
  simpa only [show (2:ℝ≥0)*2=4 from NNReal.eq (by norm_num)] using join_lip (f := ⟨fun t => 2*(t:ℝ), by fun_prop⟩)
    (g := ⟨fun t => 2-2*(t:ℝ), by fun_prop⟩) (by norm_num [zero_coe,one_coe]) twice_lip hR

noncomputable def polygonLoop (v : View) (n : ℕ) : Path triangle.start triangle.start :=
  (polygon v n).trans (basePolygon v).symm

theorem initialHeight_controls (v : View) : Controls initialHeight (polygonLoop v 0).toContinuousMap := by
  have hphase (t : I) : ∃ u : I, (polygonLoop v 0) t = basePolygon v u ∧
      initialHeight t = 2*(u:ℝ) := by
    rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · refine ⟨s, ?_, initialHeight_left s⟩
      rw [polygonLoop,polygon_zero,trans_leftTime]
    · refine ⟨unitInterval.symm s, ?_, ?_⟩
      · rw [polygonLoop,trans_rightTime]
        rfl
      · rw [initialHeight_right,unitInterval.coe_symm_eq]
        ring
  intro s t
  obtain ⟨u,hu,huH⟩ := hphase s
  obtain ⟨w,hw,hwH⟩ := hphase t
  change dist (polygonLoop v 0 s) (polygonLoop v 0 t) ≤ _
  rw [hu,hw]
  have hL := (basePolygon_lip v).dist_le_mul u w
  have hL' : dist (basePolygon v u) (basePolygon v w) ≤ |initialHeight s-initialHeight t| := by
    rw [huH,hwH,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact hL
  exact hL'.trans (abs_le.mpr ⟨by linarith [trough_le initialHeight (s:=s) (t:=t) left_mem_uIcc],
    by linarith [trough_le initialHeight (s:=s) (t:=t) right_mem_uIcc]⟩)

@[simp] theorem gridExtra_zero (v : View) (S : ℝ) (hm : 0 < m) :
    gridExtra v S hm 0 = 0 := by
  change gridMap hm (fun _ => addHeight v S) 0 = _
  rw [gridMap_zero hm (fun _ => addHeight v S) (fun _ _ _ => by simp),addHeight_zero]

@[simp] theorem gridExtra_one (v : View) (S : ℝ) (hm : 0 < m) :
    gridExtra v S hm 1 = 0 := by
  change gridMap hm (fun _ => addHeight v S) 1 = _
  rw [gridMap_one hm (fun _ => addHeight v S) (fun _ _ _ => by simp),addHeight_one]

@[simp] theorem Tiling.move_one {A B : Plane} (T : Tiling m A B) (v : View) :
    T.move v 1 = 0 := by
  change gridMap T.positive (fun i => displacement v (T.tile i)) 1 = _
  rw [gridMap_one T.positive (fun i => displacement v (T.tile i)) (fun _ _ _ => by simp),
    displacement_one]

noncomputable def loopProgress (v : View) (n : ℕ) : C(I,I) :=
  extendTime (gridProgress v (tiles n).positive) (gridProgress_one ..)

noncomputable def loopExtra (v : View) (n : ℕ) : C(I,ℝ) :=
  extendZero (gridExtra v (stepWidth n) (tiles n).positive) (gridExtra_one ..)

noncomputable def loopMove (v : View) (n : ℕ) : C(I,Plane) :=
  extendZero ((tiles n).move v) ((tiles n).move_one v)

noncomputable def heights (v : View) : ℕ → C(I,ℝ)
  | 0 => initialHeight
  | n+1 => (heights v n).comp (loopProgress v n) + loopExtra v n

theorem loopProgress_lip (v : View) (n : ℕ) : LipschitzWith 2 (loopProgress v n) :=
  extendTime_lip _ _ (gridProgress_lip v (tiles n).positive)

theorem stepWidth_cells (n : ℕ) : stepWidth n * cells n = (2:ℝ)^n := by
  unfold stepWidth
  rw [cells_eq,Nat.cast_pow,← mul_pow]
  norm_num

theorem loopExtra_lip (v : View) (n : ℕ) : LipschitzWith (16*2^n) (loopExtra v n) := by
  have h := extendZero_lip (gridExtra v (stepWidth n) (tiles n).positive)
    (gridExtra_one ..) (gridExtra_lip v (tiles n).positive (stepWidth_pos n).le)
  convert h using 1
  · apply NNReal.eq
    change (16:ℝ)*2^n = 2*(8*stepWidth n*cells n)
    linarith [stepWidth_cells n]
  · rfl

theorem heights_lip (v : View) (n : ℕ) : LipschitzWith (16*3^n) (heights v n) := by
  induction n with
  | zero =>
    exact initialHeight_lip.weaken (by norm_num)
  | succ n ih =>
    have hsum := (ih.comp (loopProgress_lip v n)).add (loopExtra_lip v n)
    have hb : (2:ℝ≥0)^n ≤ 3^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hc : (16*3^n*2+16*2^n : ℝ≥0) ≤ 16*3^(n+1) := calc
      _ ≤ 16*3^n*2+16*3^n := add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _
      _ = _ := by rw [pow_succ]; ring
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (hsum.weaken hc).dist_le_mul s t

theorem loopExtra_nonnegative (v : View) (n : ℕ) (t : I) : 0 ≤ loopExtra v n t := by
  rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp only [loopExtra,extendZero_left,extendZero_right]
  · exact gridExtra_nonnegative v (tiles n).positive (stepWidth_pos n).le s
  · exact le_rfl

theorem loopExtra_upper (v : View) (n : ℕ) (t : I) : loopExtra v n t ≤ stepWidth n / 2 := by
  rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp only [loopExtra,extendZero_left,extendZero_right]
  · exact gridExtra_le v (tiles n).positive (stepWidth_pos n).le s
  · exact div_nonneg (stepWidth_pos n).le (by norm_num)

theorem loopProgress_close (v : View) (n : ℕ) (t : I) :
    dist (loopProgress v n t) t ≤ 1 / (cells n : ℝ) := by
  rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp only [loopProgress,extendTime_left,extendTime_right]
  · change dist (leftTime (gridProgress v (tiles n).positive s)) (leftTime s) ≤ _
    rw [leftTime_dist]
    linarith [gridProgress_close v (tiles n).positive s, dist_nonneg (x := gridProgress v (tiles n).positive s) (y := s)]
  · change dist (rightTime s) (rightTime s) ≤ _
    rw [dist_self]
    positivity

theorem heights_nonnegative (v : View) (n : ℕ) (t : I) : 0 ≤ heights v n t := by
  induction n generalizing t with
  | zero =>
    rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [heights,initialHeight_left]
      linarith [s.property.1]
    · rw [heights,initialHeight_right]
      linarith [s.property.2]
  | succ n ih =>
    exact add_nonneg (ih _) (loopExtra_nonnegative v n t)

theorem heights_endpoints (v : View) (n : ℕ) : heights v n 0 = 0 ∧ heights v n 1 = 0 := by
  induction n with
  | zero =>
    rw [heights,← leftTime_zero,initialHeight_left]
    have h0 : ((leftTime (0:I)):ℝ) = 0 := by rw [leftTime_zero,zero_coe]
    constructor
    · norm_num [zero_coe]
    · rw [← rightTime_one,initialHeight_right,one_coe]
      ring
  | succ n ih =>
    have hl : loopProgress v n 0 = 0 := by
      conv_lhs => rw [← leftTime_zero]
      simp only [loopProgress,extendTime_left,ContinuousMap.comp_apply,gridProgress_zero]
      exact leftTime_zero
    have hr : loopProgress v n 1 = 1 := by
      conv_lhs => rw [← rightTime_one]
      simp only [loopProgress,extendTime_right]
      exact rightTime_one
    have hL : loopExtra v n 0 = 0 := by
      conv_lhs => rw [← leftTime_zero]
      simp only [loopExtra,extendZero_left,gridExtra_zero]
    have hR : loopExtra v n 1 = 0 := by
      conv_lhs => rw [← rightTime_one]
      simp only [loopExtra,extendZero_right,ContinuousMap.const_apply]
    exact ⟨by simp only [heights,ContinuousMap.add_apply,ContinuousMap.comp_apply,hl,hL,ih.1,add_zero],
      by simp only [heights,ContinuousMap.add_apply,ContinuousMap.comp_apply,hr,hR,ih.2,add_zero]⟩

theorem polygonLoop_refine (v : View) (n : ℕ) :
    (polygonLoop v (n+1)).toContinuousMap =
      (polygonLoop v n).toContinuousMap.comp (loopProgress v n) + loopMove v n := by
  apply ContinuousMap.ext
  intro t
  rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · simp only [polygonLoop,Path.coe_toContinuousMap,trans_leftTime,loopProgress,
      extendTime_left,ContinuousMap.comp_apply,loopMove,extendZero_left,ContinuousMap.add_apply]
    change (tiles n).refine.walk v s = (tiles n).walk v (gridProgress v (tiles n).positive s) +
      (tiles n).move v s
    exact (tiles n).refine_walk_apply v s
  · simp only [polygonLoop,Path.coe_toContinuousMap,trans_rightTime,loopProgress,
      extendTime_right,ContinuousMap.comp_apply,loopMove,extendZero_right,ContinuousMap.add_apply,
      ContinuousMap.const_apply,add_zero]

theorem loopHair (v : View) (n : ℕ) (u : I) (hu : 0 < loopExtra v n u) :
    ∃ a b : I, u ∈ Ioo a b ∧ loopExtra v n a = 0 ∧ loopExtra v n b = 0 ∧
      (∀ t ∈ Icc a b, loopProgress v n t = loopProgress v n u) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (loopMove v n s) (loopMove v n t) ≤
        |loopExtra v n s-loopExtra v n t|) := by
  rcases time_cases u with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · simp only [loopExtra,extendZero_left] at hu
    obtain ⟨a,b,hab,ha,hb,hflat,hpair⟩ := (tiles n).hair v (stepWidth_pos n).le
      (tiles_width n) hu
    have inLeft (t : I) (ht : t ∈ Icc (leftTime a) (leftTime b)) :
        ∃ w ∈ Icc a b, t = leftTime w := by
      rcases time_cases t with ⟨w,rfl⟩ | ⟨w,rfl⟩
      · exact ⟨w,⟨leftTime_mono.le_iff_le.mp ht.1,leftTime_mono.le_iff_le.mp ht.2⟩,rfl⟩
      · have hEq : rightTime w = leftTime b := le_antisymm ht.2
          ((leftTime_le b).trans (rightTime_ge w))
        exact ⟨b,⟨hab.1.le.trans hab.2.le,le_rfl⟩,hEq⟩
    refine ⟨leftTime a,leftTime b,⟨leftTime_mono hab.1,leftTime_mono hab.2⟩,
      ?_, ?_, ?_, ?_⟩
    · simpa only [loopExtra,extendZero_left] using ha
    · simpa only [loopExtra,extendZero_left] using hb
    · intro t ht
      obtain ⟨w,hw,rfl⟩ := inLeft t ht
      simp only [loopProgress,extendTime_left,ContinuousMap.comp_apply,cLeft,hflat w hw]
    · intro s hs t ht
      obtain ⟨s',hs',heq⟩ := inLeft s hs
      obtain ⟨t',ht',heq'⟩ := inLeft t ht
      rw [heq,heq']
      simpa only [loopMove,loopExtra,extendZero_left] using hpair s' hs' t' ht' 
  · simp only [loopExtra,extendZero_right,ContinuousMap.const_apply,lt_self_iff_false] at hu

theorem heights_controls (v : View) (n : ℕ) : Controls (heights v n) (polygonLoop v n).toContinuousMap := by
  induction n with
  | zero => exact initialHeight_controls v
  | succ n ih =>
    rw [heights,polygonLoop_refine]
    apply controls_refine ih (loopProgress v n)
      (extendTime_monotone _ _ (gridProgress_monotone v (tiles n).positive))
      (loopExtra v n) (loopMove v n) (loopExtra_nonnegative v n) _ (loopHair v n)
    intro t
    rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
      simp only [loopMove,loopExtra,extendZero_left,extendZero_right,ContinuousMap.const_apply]
    · exact (tiles n).move_bound v (tiles_width n) s
    · rw [norm_zero]

theorem heights_cauchy (v : View) : CauchySeq (heights v) := by
  apply cauchySeq_of_le_geometric (3/4) 17 (by norm_num)
  intro n
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro t
  rw [dist_comm]
  change |heights v n (loopProgress v n t)+loopExtra v n t-heights v n t| ≤ _
  rw [show heights v n (loopProgress v n t)+loopExtra v n t-heights v n t =
    (heights v n (loopProgress v n t)-heights v n t)+loopExtra v n t by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (loopExtra_nonnegative v n t)]
  have hD := (heights_lip v n).dist_le_mul (loopProgress v n t) t
  have hc := loopProgress_close v n t
  rw [Real.dist_eq] at hD
  push_cast at hD
  have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (16:ℝ)*3^n)
  have hK : (16:ℝ)*3^n * (1/(cells n : ℝ)) = 16*(3/4)^n := by
    rw [cells_eq,Nat.cast_pow,div_pow]
    ring
  rw [hK] at h
  have hw : stepWidth n ≤ (3/4:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith [hD.trans h,loopExtra_upper v n t, pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) n]

theorem limit_controls (p : Path triangle.start triangle.finish)
    (hp : ∀ v : View, Tendsto (fun n => (polygon v n).toContinuousMap) atTop (𝓝 p.toContinuousMap))
    (v : View) :
    ∃ h : C(I,ℝ), (∀ t, 0 ≤ h t) ∧ h 0 = 0 ∧ h 1 = 0 ∧
      Controls h (p.trans (basePolygon v).symm).toContinuousMap := by
  obtain ⟨h,hh⟩ := cauchySeq_tendsto_of_complete (heights_cauchy v)
  have hpoint (t : I) : Tendsto (fun n => heights v n t) atTop (𝓝 (h t)) :=
    (continuous_eval_const t).tendsto h |>.comp hh
  have h₀ : h 0 = 0 := tendsto_nhds_unique (hpoint 0) (by
    simpa only [funext fun n => (heights_endpoints v n).1] using
      (tendsto_const_nhds (f := atTop) (x := (0:ℝ))))
  have h₁ : h 1 = 0 := tendsto_nhds_unique (hpoint 1) (by
    simpa only [funext fun n => (heights_endpoints v n).2] using
      (tendsto_const_nhds (f := atTop) (x := (0:ℝ))))
  have hnn : ∀ t, 0 ≤ h t := fun t =>
    le_of_tendsto_of_tendsto tendsto_const_nhds (hpoint t)
      (Eventually.of_forall fun n => heights_nonnegative v n t)
  have hlimit : Tendsto (fun n => (polygonLoop v n).toContinuousMap) atTop
      (𝓝 (p.trans (basePolygon v).symm).toContinuousMap) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => dist (polygon v n).toContinuousMap p.toContinuousMap)
    · intro n
      apply ContinuousMap.dist_le_iff_of_nonempty.mpr
      intro t
      rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩
      · simp only [polygonLoop,Path.coe_toContinuousMap,trans_leftTime]
        exact ContinuousMap.dist_apply_le_dist s
      · simp only [polygonLoop,Path.coe_toContinuousMap,trans_rightTime,dist_self]
        exact dist_nonneg
    · exact tendsto_iff_dist_tendsto_zero.1 (hp v)
  exact ⟨h,hnn,h₀,h₁,controls_limit hh hlimit (heights_controls v)⟩

end OMA.X_mo_265883

namespace OMA.X_mo_265883

open OMA.S_mo_265883

noncomputable def symmMap : C(I,I) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩

theorem abs_height_le (h : C(I,ℝ)) (s t : I) :
    |h s-h t| ≤ h s+h t-2*trough h s t :=
  abs_le.mpr ⟨by linarith [trough_le h (s:=s) (t:=t) left_mem_uIcc],
    by linarith [trough_le h (s:=s) (t:=t) right_mem_uIcc]⟩

theorem controls_rev {P : Type} [MetricSpace P] {h : C(I,ℝ)} {f : C(I,P)}
    (hc : Controls h f) : Controls (h.comp symmMap) (f.comp symmMap) := by
  apply controls_ordered
  intro s t hst
  have hr : unitInterval.symm t ≤ unitInterval.symm s := by
    change 1 - (t:ℝ) ≤ 1-(s:ℝ)
    exact sub_le_sub_left (show (s : ℝ) ≤ (t : ℝ) from hst) _
  obtain ⟨u,hu,hu'⟩ := trough_attained h (symmMap s) (symmMap t)
  have huf : unitInterval.symm u ∈ uIcc s t := by
    rw [uIcc_of_le hst]
    change u ∈ uIcc (unitInterval.symm s) (unitInterval.symm t) at hu
    rw [uIcc_comm, uIcc_of_le hr] at hu
    change (s:ℝ) ≤ 1-(u:ℝ) ∧ 1-(u:ℝ) ≤ (t:ℝ)
    have h₁ : 1-(t:ℝ) ≤ (u:ℝ) := hu.1
    have h₂ : (u:ℝ) ≤ 1-(s:ℝ) := hu.2
    constructor <;> linarith
  have hm := trough_le (h.comp symmMap) huf
  have hmap : symmMap (unitInterval.symm u) = u := unitInterval.symm_symm u
  rw [ContinuousMap.comp_apply,hmap,hu'] at hm
  change dist (f (symmMap s)) (f (symmMap t)) ≤
    h (symmMap s)+h (symmMap t)-2*trough (h.comp symmMap) s t
  linarith [hc (symmMap s) (symmMap t)]

theorem controls_join {P : Type} [MetricSpace P] {h k : C(I,ℝ)} {f g : C(I,P)}
    (hj : f 1 = g 0) (hN : ∀ t, 0 ≤ h t) (kN : ∀ t, 0 ≤ k t)
    (h₁ : h 1 = 0) (k₀ : k 0 = 0) (hc : Controls h f) (kc : Controls k g) :
    Controls (join h k (h₁.trans k₀.symm)) (join f g hj) := by
  let H := join h k (h₁.trans k₀.symm)
  let F := join f g hj
  have caseL (s t : I) : dist (F (leftTime s)) (F (leftTime t)) ≤
      H (leftTime s) + H (leftTime t) - 2*trough H (leftTime s) (leftTime t) := by
    obtain ⟨u,hu,hu'⟩ := trough_attained h s t
    have hm := trough_le H (leftTime_mono.monotone.image_uIcc_subset ⟨u,hu,rfl⟩)
    change trough H _ _ ≤ join h k _ (leftTime u) at hm
    rw [join_left,hu'] at hm
    change dist (join f g hj (leftTime s)) (join f g hj (leftTime t)) ≤
      join h k _ (leftTime s) + join h k _ (leftTime t) - _
    rw [join_left,join_left,join_left,join_left]
    linarith [hc s t]
  have caseR (s t : I) : dist (F (rightTime s)) (F (rightTime t)) ≤
      H (rightTime s) + H (rightTime t) - 2*trough H (rightTime s) (rightTime t) := by
    obtain ⟨u,hu,hu'⟩ := trough_attained k s t
    have hm := trough_le H (rightTime_mono.monotone.image_uIcc_subset ⟨u,hu,rfl⟩)
    change trough H _ _ ≤ join h k _ (rightTime u) at hm
    rw [join_right,hu'] at hm
    change dist (join f g hj (rightTime s)) (join f g hj (rightTime t)) ≤
      join h k _ (rightTime s) + join h k _ (rightTime t) - _
    rw [join_right,join_right,join_right,join_right]
    linarith [kc s t]
  have caseM (s t : I) : dist (F (leftTime s)) (F (rightTime t)) ≤
      H (leftTime s) + H (rightTime t) - 2*trough H (leftTime s) (rightTime t) := by
    have hlo : leftTime s ≤ halfway := leftTime_mono.monotone s.property.2
    have hhi : halfway ≤ rightTime t := rightTime_zero ▸ rightTime_mono.monotone t.property.1
    have hm := trough_le H (show halfway ∈ uIcc (leftTime s) (rightTime t) by
      rw [uIcc_of_le (hlo.trans hhi)]
      exact ⟨hlo,hhi⟩)
    change trough H _ _ ≤ join h k _ (leftTime 1) at hm
    rw [join_left,h₁] at hm
    change dist (join f g hj (leftTime s)) (join f g hj (rightTime t)) ≤
      join h k _ (leftTime s)+join h k _ (rightTime t)-_
    rw [join_left,join_right,join_left,join_right]
    have hjoin := dist_triangle (f s) (f 1) (g t)
    rw [hj] at hjoin
    have hleft := hc s 1
    rw [h₁,hj] at hleft
    have hright := kc 0 t
    rw [k₀] at hright
    linarith [le_trough h (s:=s) (t:=1) (fun u _ => hN u),
      le_trough k (s:=0) (t:=t) (fun u _ => kN u)]
  intro s t
  rcases time_cases s with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
    rcases time_cases t with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact caseL s t
  · exact caseM s t
  · rw [dist_comm,add_comm,trough_comm]
    exact caseM t s
  · exact caseR s t

noncomputable def rotate {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) : C(I,P) where
  toFun t := if (t:ℝ) ≤ 3/4 then (asPath f).extend ((t:ℝ)+1/4)
             else (asPath f).extend ((t:ℝ)-3/4)
  continuous_toFun := by
    apply (Continuous.if_le (f := fun x : ℝ => x) (g := fun _ => 3/4)
      (f' := fun x : ℝ => (asPath f).extend (x+1/4))
      (g' := fun x : ℝ => (asPath f).extend (x-3/4))
      ((asPath f).continuous_extend.comp (by fun_prop))
      ((asPath f).continuous_extend.comp (by fun_prop)) continuous_id continuous_const ?_).comp
        continuous_subtype_val
    intro t ht
    rw [ht,show (3/4:ℝ)+1/4=1 by ring,sub_self]
    simpa using h.symm

theorem rotate_first {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I)
    (ht : (t:ℝ) ≤ 3/4) :
    rotate f h t = f ⟨(t:ℝ)+1/4,⟨by linarith [t.property.1],by linarith⟩⟩ := by
  simp only [rotate,ContinuousMap.coe_mk,dif_pos,if_pos ht]
  exact Path.extend_apply _ _

theorem rotate_last {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I)
    (ht : 3/4 ≤ (t:ℝ)) :
    rotate f h t = f ⟨(t:ℝ)-3/4,⟨by linarith,by linarith [t.property.2]⟩⟩ := by
  rcases ht.eq_or_lt with he | he
  · have h₁ : (t:ℝ)+1/4 = 1 := by linarith
    have h₀ : (t:ℝ)-3/4 = 0 := by linarith
    rw [rotate_first f h t he.ge]
    have h₁' : (⟨(t:ℝ)+1/4,by rw [h₁]; exact ⟨by norm_num,le_rfl⟩⟩ : I) = 1 :=
      Subtype.ext h₁
    have h₀' : (⟨(t:ℝ)-3/4,by rw [h₀]; exact ⟨le_rfl,by norm_num⟩⟩ : I) = 0 :=
      Subtype.ext h₀
    rw [h₁',h₀',h]
  · simp only [rotate,ContinuousMap.coe_mk,if_neg he.not_ge]
    exact Path.extend_apply _ _

theorem rotate_00 {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I) :
    rotate f h (leftTime (leftTime t)) = f (leftTime (rightTime t)) := by
  rw [rotate_first _ _ _ (by change (t:ℝ)/2/2 ≤ 3/4; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change (t:ℝ)/2/2+1/4 = ((t:ℝ)+1)/2/2
  ring

theorem rotate_01 {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I) :
    rotate f h (leftTime (rightTime t)) = f (rightTime (leftTime t)) := by
  rw [rotate_first _ _ _ (by change ((t:ℝ)+1)/2/2 ≤ 3/4; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change ((t:ℝ)+1)/2/2+1/4 = ((t:ℝ)/2+1)/2
  ring

theorem rotate_10 {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I) :
    rotate f h (rightTime (leftTime t)) = f (rightTime (rightTime t)) := by
  rw [rotate_first _ _ _ (by change ((t:ℝ)/2+1)/2 ≤ 3/4; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change ((t:ℝ)/2+1)/2+1/4 = (((t:ℝ)+1)/2+1)/2
  ring

theorem rotate_11 {P : Type*} [TopologicalSpace P] (f : C(I,P)) (h : f 0 = f 1) (t : I) :
    rotate f h (rightTime (rightTime t)) = f (leftTime (leftTime t)) := by
  rw [rotate_last _ _ _ (by change 3/4 ≤ (((t:ℝ)+1)/2+1)/2; linarith [t.property.1])]
  congr 1
  apply Subtype.ext
  change (((t:ℝ)+1)/2+1)/2-3/4 = (t:ℝ)/2/2
  ring

theorem quad_cases (t : I) : (∃ s, t = leftTime (leftTime s)) ∨
    (∃ s, t = leftTime (rightTime s)) ∨ (∃ s, t = rightTime (leftTime s)) ∨
    (∃ s, t = rightTime (rightTime s)) := by
  rcases time_cases t with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;> rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · exact Or.inl ⟨s,rfl⟩
  · exact Or.inr (Or.inl ⟨s,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,rfl⟩))

theorem rotate_factor {P : Type} [TopologicalSpace P] (f : C(I,P))
    (hf : f 0 = f 1) (emb : C(P,L2)) (H : FactorsThroughDendriteLoop (emb ∘ f)) :
    FactorsThroughDendriteLoop (emb ∘ rotate f hf) := by
  obtain ⟨X, met, comp, lpc, arcs, loop, loop_eq, proj, hp⟩ := H
  refine ⟨X,met,comp,lpc,arcs,rotate loop loop_eq,?_,proj,?_⟩
  · rw [rotate_first loop loop_eq 0 (by norm_num [zero_coe]),
      rotate_last loop loop_eq 1 (by norm_num [one_coe])]
    congr 1
    apply Subtype.ext
    change (0:ℝ)+1/4=(1:ℝ)-3/4
    ring
  · intro t
    rcases quad_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
      simp only [Function.comp_apply,rotate_00,rotate_01,rotate_10,rotate_11] <;>
      exact hp _

noncomputable def embedFun (x : Plane) : L2 :=
  lp.single (E := fun _ : ℕ => ℝ) 2 0 x.1 + lp.single (E := fun _ : ℕ => ℝ) 2 1 x.2

noncomputable def embed : C(Plane,L2) where
  toFun := embedFun
  continuous_toFun := by
    have hl : Continuous (fun x : Plane => lp.single (E := fun _ : ℕ => ℝ) 2 0 x.1) :=
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p:=2) 0).continuous.comp continuous_fst
    have hr : Continuous (fun x : Plane => lp.single (E := fun _ : ℕ => ℝ) 2 1 x.2) :=
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p:=2) 1).continuous.comp continuous_snd
    exact hl.add hr

theorem embed_injective : Injective embed := by
  intro x y h
  apply Prod.ext
  · have h₀ := congrArg (fun f : L2 => f 0) h
    change embedFun x 0 = embedFun y 0 at h₀
    simpa [embedFun,lp.single_apply, Pi.single_apply] using h₀
  · have h₁ := congrArg (fun f : L2 => f 1) h
    change embedFun x 1 = embedFun y 1 at h₁
    simpa [embedFun,lp.single_apply, Pi.single_apply] using h₁

theorem basePolygon_injective (v : View) : Injective (basePolygon v) := by
  intro s t h
  cases v
  · have hsum (u : I) : (basePolygon .legs u).1+(basePolygon .legs u).2 = 2*(u:ℝ) := by
      rw [basePolygon_legs]
      rcases le_total (u:ℝ) (1/2) with hu | hu
      · rw [max_eq_right (by linarith),min_eq_left (by linarith),zero_add]
      · rw [max_eq_left (by linarith),min_eq_right (by linarith)]
        ring
    apply Subtype.ext
    linarith [hsum s, hsum t, congrArg (fun x : Plane => x.1+x.2) h]
  · rw [basePolygon_diagonal,basePolygon_diagonal] at h
    exact Subtype.ext (congrArg Prod.fst h)

theorem bend_not_diagonal (s : I) : basePolygon .legs halfway ≠ basePolygon .diagonal s := by
  rw [basePolygon_legs,basePolygon_diagonal]
  change (max (2*((1:ℝ)/2)-1) 0,min (2*((1:ℝ)/2)) 1) ≠ ((s:ℝ),(s:ℝ))
  rintro h
  norm_num at h
  have h₁ := h.1
  have h₂ := h.2
  change (0:ℝ) = (s:ℝ) at h₁
  change (1:ℝ) = (s:ℝ) at h₂
  linarith

theorem boundary_not_factor :
    ¬ FactorsThroughDendriteLoop (embed ∘
      ((basePolygon .diagonal).symm.trans (basePolygon .legs)).toContinuousMap) := by
  rintro ⟨X, met, comp, lpc, arcs, loop, loop_eq, proj, hp⟩
  letI : MetricSpace X := met
  letI : CompactSpace X := comp
  letI : LocPathConnectedSpace X := lpc
  let e : I → X := fun t => loop (rightTime t)
  let g : I → X := fun t => loop (leftTime (unitInterval.symm t))
  have he (t : I) : proj (e t) = embed (basePolygon .legs t) := by
    simpa only [e,Function.comp_apply,Path.coe_toContinuousMap,trans_rightTime] using
      (hp (rightTime t)).symm
  have hg (t : I) : proj (g t) = embed (basePolygon .diagonal t) := by
    simpa only [g,Function.comp_apply,Path.coe_toContinuousMap,trans_leftTime,
      Path.symm_apply,unitInterval.symm_symm] using (hp (leftTime (unitInterval.symm t))).symm
  have hemb : Topology.IsEmbedding e :=
    ((loop.continuous.comp rightTime_cont).isClosedEmbedding
      (fun s t h => basePolygon_injective .legs (embed_injective ((he s).symm.trans ((congrArg proj h).trans (he t)))))).isEmbedding
  have hgmb : Topology.IsEmbedding g :=
    ((loop.continuous.comp (leftTime_cont.comp unitInterval.continuous_symm)).isClosedEmbedding
      (fun s t h => basePolygon_injective .diagonal (embed_injective ((hg s).symm.trans ((congrArg proj h).trans (hg t)))))).isEmbedding
  have g0 : g 0 = e 0 := by
    simp only [g,e,unitInterval.symm_zero,rightTime_zero,halfway]
  have g1 : g 1 = e 1 := by
    simp only [g,e,unitInterval.symm_one,leftTime_zero,rightTime_one,loop_eq]
  have hne : e 0 ≠ e 1 := hemb.injective.ne (by intro h; have hc := congrArg Subtype.val h; norm_num [zero_coe,one_coe] at hc : (0:I) ≠ 1)
  obtain ⟨S,hS,huniq⟩ := arcs (e 0) (e 1) hne
  have h₁ := huniq (range e) ⟨e,hemb,rfl,rfl,rfl⟩
  have h₂ := huniq (range g) ⟨g,hgmb,g0,g1,rfl⟩
  have hrg : range e = range g := h₁.trans h₂.symm
  obtain ⟨s,hs⟩ : e halfway ∈ range g := hrg ▸ mem_range_self halfway
  exact bend_not_diagonal s (embed_injective (by rw [← he,← hg,hs]))

theorem backtrack_factors (p : Path triangle.start triangle.finish) :
    FactorsThroughDendriteLoop (embed ∘ (p.symm.trans p).toContinuousMap) := by
  let phase : C(I,I) :=
    join symmMap (ContinuousMap.id I) (by exact unitInterval.symm_one)
  let h : C(I,ℝ) := ⟨fun t => 1-(phase t:ℝ), continuous_const.sub
    (continuous_subtype_val.comp phase.continuous)⟩
  have hN (t : I) : 0 ≤ h t := sub_nonneg.mpr (phase t).property.2
  have h₀ : h 0 = 0 := by
    change 1-(phase 0:ℝ) = 0
    have hp : phase 0 = 1 := by
      conv_lhs => rw [← leftTime_zero]
      simp [phase,symmMap]
    rw [hp,one_coe,sub_self]
  have h₁ : h 1 = 0 := by
    change 1-(phase 1:ℝ) = 0
    have hp : phase 1 = 1 := by
      conv_lhs => rw [← rightTime_one]
      exact join_right symmMap (ContinuousMap.id I) unitInterval.symm_one 1
    rw [hp,one_coe,sub_self]
  have hc : Controls h phase := by
    intro s t
    apply le_trans _ (abs_height_le h s t)
    change |(phase s:ℝ)-(phase t:ℝ)| ≤ |1-(phase s:ℝ)-(1-(phase t:ℝ))|
    rw [show 1-(phase s:ℝ)-(1-(phase t:ℝ)) = (phase t:ℝ)-(phase s:ℝ) by ring,abs_sub_comm]
  have H := factor_height hN h₀ h₁ phase (embed.comp p.toContinuousMap) hc
  convert H using 1
  funext t
  rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
    simp [phase,symmMap,Function.comp_apply,Path.coe_toContinuousMap,trans_leftTime,trans_rightTime]

theorem full_loop_factors (p : Path triangle.start triangle.finish)
    (hp : ∀ v : View, Tendsto (fun n => (polygon v n).toContinuousMap) atTop (𝓝 p.toContinuousMap)) :
    FactorsThroughDendriteLoop (embed ∘
      ((p.symm.trans p).trans ((basePolygon .diagonal).symm.trans (basePolygon .legs))).toContinuousMap) := by
  obtain ⟨h,hN,h₀,h₁,hc⟩ := limit_controls p hp .legs
  obtain ⟨k,kN,k₀,k₁,kc⟩ := limit_controls p hp .diagonal
  let l := (basePolygon .legs).trans p.symm
  let d := p.trans (basePolygon .diagonal).symm
  let w := l.trans d
  let rev := h.comp symmMap
  let ht : C(I,ℝ) := join rev k (by
    change h (unitInterval.symm 1) = k 0
    rw [unitInterval.symm_one,h₀,k₀])
  have hrev : Controls rev l.toContinuousMap := by
    have hh := controls_rev hc
    have heq : ((p.trans (basePolygon .legs).symm).toContinuousMap.comp symmMap) =
        l.toContinuousMap := by
      change (p.trans (basePolygon .legs).symm).symm.toContinuousMap = _
      simp [l]
    simpa only [heq] using hh
  have hcontrol : Controls ht w.toContinuousMap := by
    have hw : w.toContinuousMap = join l.toContinuousMap d.toContinuousMap (by simp) := by
      apply ContinuousMap.ext
      intro t
      rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
        simp [w,trans_leftTime,trans_rightTime]
    rw [hw]
    exact controls_join (h := rev) _ (fun t => hN _) kN
      (show rev 1 = 0 from by simpa [rev,symmMap] using h₀) k₀ hrev kc
  have hnonneg (t : I) : 0 ≤ ht t := by
    rcases time_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
      simp only [ht, join_left,join_right]
    · exact hN _
    · exact kN _
  have ht0 : ht 0 = 0 := by
    conv_lhs => rw [← leftTime_zero]
    simpa [ht,rev,symmMap] using h₁
  have ht1 : ht 1 = 0 := by
    conv_lhs => rw [← rightTime_one]
    simpa [ht] using k₁
  have hw : w.toContinuousMap 0 = w.toContinuousMap 1 := by simp
  have H := rotate_factor w.toContinuousMap hw embed
      (factor_height hnonneg ht0 ht1 w.toContinuousMap embed hcontrol)
  convert H using 1
  funext t
  rcases quad_cases t with ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
    simp [w,l,d,Function.comp_apply,trans_leftTime,trans_rightTime,rotate_00,rotate_01,rotate_10,rotate_11]

end OMA.X_mo_265883

open OMA.X_mo_265883 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265883.main) := by
  intro H
  obtain ⟨p,hp⟩ := polygon_limits
  let α := (p.symm.trans p).map embed.continuous
  let β := ((basePolygon .diagonal).symm.trans (basePolygon .legs)).map embed.continuous
  have hα : OMA.S_mo_265883.FactorsThroughDendriteLoop (⇑α) :=
    backtrack_factors p
  have hαβ : OMA.S_mo_265883.FactorsThroughDendriteLoop (⇑(α.trans β)) := by
    have h := full_loop_factors p hp
    simpa only [α,β,← Path.map_trans,Path.map_coe,Path.coe_toContinuousMap] using h
  exact boundary_not_factor (H _ _ _ α β hα hαβ)
