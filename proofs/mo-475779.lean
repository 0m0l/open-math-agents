import OMAStatements.S_mo_475779
import Mathlib.Tactic.Positivity

/-!
# A weighted rearrangement with simultaneous control of all levels

Credit: @RiverMint78

We flatten the log density and put its mass into the area of concentric
disks. At every radius the new height is a generalized inverse of the
old weighted distribution. Continuity from below of a measure makes
the strict superlevels exact even across jumps or infinite tails.
When the domain is connected and has a boundary, intermediate values
occur on patches of positive mass, which prevents jumps of the inverse.
-/

open OMA.S_mo_475779
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace RadialMass

private def coord (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x‖ ^ 2 * Real.pi)

private lemma coord_cont : Continuous coord :=
  ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)

private lemma coord_mono {x y : Plane} (h : ‖x‖ ≤ ‖y‖) : coord x ≤ coord y :=
  ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) h 2) Real.pi_pos.le)

private def disk (M : ℝ≥0∞) : Set Plane := {x | coord x ≤ M}

private def inside (M : ℝ≥0∞) : Set Plane := {x | coord x < M}

private lemma disk_eq {M : ℝ≥0∞} (h : M ≠ ⊤) :
    disk M = closedBall 0 (Real.sqrt (M.toReal / Real.pi)) := by
  ext x
  rw [disk, mem_ofPred_eq, coord, ENNReal.ofReal_le_iff_le_toReal h,
    mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg x) (by positivity),
    le_div_iff₀ Real.pi_pos]

private lemma inside_eq {M : ℝ≥0∞} (h : M ≠ ⊤) :
    inside M = ball 0 (Real.sqrt (M.toReal / Real.pi)) := by
  ext x
  rw [inside, mem_ofPred_eq, coord, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h,
    mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg x), lt_div_iff₀ Real.pi_pos]

private lemma inside_top : inside ⊤ = univ := by
  exact eq_univ_of_forall fun _ => ENNReal.ofReal_lt_top

private lemma disk_top : disk ⊤ = univ :=
  eq_univ_of_forall fun x => (show coord x ≤ ⊤ from le_top)

private lemma disk_convex (M : ℝ≥0∞) : Convex ℝ (disk M) := by
  rcases eq_or_ne M ⊤ with rfl | h
  · rw [disk_top]
    exact convex_univ
  rw [disk_eq h]
  exact convex_closedBall _ _

private lemma disk_interior (M : ℝ≥0∞) : interior (disk M) = inside M := by
  rcases eq_or_ne M ⊤ with rfl | h
  · rw [disk_top, inside_top, interior_univ]
  rw [disk_eq h, interior_closedBall', inside_eq h]

private lemma finite_area {M : ℝ≥0∞} (h : M ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (M.toReal / Real.pi)) ^ 2 * ENNReal.ofReal Real.pi = M := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ Real.pi_pos.ne',
    ENNReal.ofReal_toReal h]

private lemma plane_area : volume (univ : Set Plane) = ⊤ := by
  by_contra h
  let M := volume (univ : Set Plane)
  have hM : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h, ENNReal.one_ne_top⟩
  have hl : M + 1 ≤ M := by
    calc
      M + 1 = volume (inside (M + 1)) := by
        rw [inside_eq hM, EuclideanSpace.volume_ball_fin_two, finite_area hM]
      _ ≤ M := measure_mono (subset_univ _)
  have hgt : M + 0 < M + 1 := ENNReal.add_lt_add_left h zero_lt_one
  exact hl.not_gt (by simpa using hgt)

private lemma inside_area (M : ℝ≥0∞) : volume (inside M) = M := by
  rcases eq_or_ne M ⊤ with rfl | h
  · rw [inside_top, plane_area]
  rw [inside_eq h, EuclideanSpace.volume_ball_fin_two, finite_area h]

private lemma disk_area (M : ℝ≥0∞) : volume (disk M) = M := by
  rcases eq_or_ne M ⊤ with rfl | h
  · rw [disk_top, plane_area]
  rw [disk_eq h, EuclideanSpace.volume_closedBall_fin_two, finite_area h]

variable {Ω : Set Plane} {u ψ : Plane → ℝ} {a b : ℝ}

private lemma mass_le (Ω : Set Plane) (u ψ : Plane → ℝ) (t : ℝ) :
    mass Ω u ψ t ≤ area u Ω := measure_mono fun _ hx => hx.1

private lemma falling (Ω : Set Plane) (u ψ : Plane → ℝ) :
    Antitone (mass Ω u ψ) :=
  fun _ _ h => measure_mono fun _ hx => ⟨hx.1, h.trans_lt hx.2⟩

private lemma higher {t : ℝ} {r : ℝ≥0∞} (h : r < mass Ω u ψ t) :
    ∃ s : ℝ, t < s ∧ r < mass Ω u ψ s := by
  let I := {q : ℚ // t < (q : ℝ)}
  let S (q : I) := {x ∈ Ω | (q.val : ℝ) < ψ x}
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total (i.val : ℝ) j.val with hij | hji
    · exact ⟨i, Subset.rfl, fun _ hx => ⟨hx.1, hij.trans_lt hx.2⟩⟩
    · exact ⟨j, fun _ hx => ⟨hx.1, hji.trans_lt hx.2⟩, Subset.rfl⟩
  have he : {x ∈ Ω | t < ψ x} = ⋃ q, S q := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hx.2
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hx.1, hq'⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨hq.1, q.property.trans hq.2⟩
  rw [mass, he, hd.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q.val, q.property, hq⟩

private def heights (Ω : Set Plane) (u ψ : Plane → ℝ) (a : ℝ) (x : Plane) : Set ℝ :=
  insert a {s | coord x < mass Ω u ψ s}

private def shape (Ω : Set Plane) (u ψ : Plane → ℝ) (a : ℝ) (x : Plane) : ℝ :=
  sSup (heights Ω u ψ a x)

private lemma upper (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (u : Plane → ℝ) (x : Plane) :
    b ∈ upperBounds (heights Ω u ψ a x) := by
  rintro t (rfl | ht)
  · exact hab
  change coord x < mass Ω u ψ t at ht
  by_contra! h
  have he : {y ∈ Ω | t < ψ y} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      ((hr hy.1).2.trans h.le).not_gt hy.2
  rw [mass, he, measure_empty] at ht
  exact not_lt_of_ge bot_le ht

private lemma shape_range (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (u : Plane → ℝ)
    (x : Plane) : shape Ω u ψ a x ∈ Icc a b := by
  have hn : a ∈ heights Ω u ψ a x := mem_insert _ _
  exact ⟨le_csSup ⟨b, upper hab hr u x⟩ hn, csSup_le ⟨a, hn⟩ (upper hab hr u x)⟩

private lemma shape_gt (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (u : Plane → ℝ)
    (x : Plane) {t : ℝ} (ht : a ≤ t) :
    t < shape Ω u ψ a x ↔ coord x < mass Ω u ψ t := by
  have hn : a ∈ heights Ω u ψ a x := mem_insert _ _
  rw [shape, lt_csSup_iff ⟨b, upper hab hr u x⟩ ⟨a, hn⟩]
  constructor
  · rintro ⟨s, rfl | hs, hst⟩
    · exact (ht.not_gt hst).elim
    · exact lt_of_lt_of_le hs (falling Ω u ψ hst.le)
  · intro h
    obtain ⟨s, hs, hmass⟩ := higher h
    exact ⟨s, Or.inr hmass, hs⟩

private lemma lower_open (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (u : Plane → ℝ)
    (t : ℝ) : IsOpen {x | t < shape Ω u ψ a x} := by
  rcases lt_or_ge t a with h | h
  · have he : {x | t < shape Ω u ψ a x} = univ :=
      eq_univ_of_forall fun x => h.trans_le (shape_range hab hr u x).1
    rw [he]
    exact isOpen_univ
  · simp only [shape_gt hab hr u _ h]
    exact isOpen_lt coord_cont continuous_const

/-- An intermediate height occurs on an open patch, so a finite positive
tail cannot remain unchanged as the threshold rises. -/
private lemma strict_loss (hu : Continuous u) (hp : ContinuousOn ψ Ω)
    (ha : {x ∈ Ω | ψ x = a} = frontier Ω) (hc : IsPreconnected Ω)
    (hne : (frontier Ω).Nonempty) {s t : ℝ} (hs : a ≤ s) (hst : s < t)
    (hpos : 0 < mass Ω u ψ s) (hfin : mass Ω u ψ s ≠ ⊤) :
    mass Ω u ψ t < mass Ω u ψ s := by
  obtain ⟨x, hx⟩ := hne
  rw [← ha] at hx
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ω, s < ψ y := by
    by_contra! hn
    have he : {y ∈ Ω | s < ψ y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y h => (hn y h.1).not_gt h.2
    rw [mass, he, measure_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨r, hsr, hrt⟩ := exists_between (lt_min hst hy')
  obtain ⟨z, hz, hzr⟩ := hc.intermediate_value hx.1 hy hp
    (show r ∈ Icc (ψ x) (ψ y) from
      ⟨hx.2.le.trans (hs.trans hsr.le), (lt_min_iff.mp hrt).2.le⟩)
  have hzi : Ω ∈ 𝓝 z := by
    rw [← mem_interior_iff_mem_nhds]
    by_contra hn
    have hz' : z ∈ frontier Ω := ⟨subset_closure hz, hn⟩
    rw [← ha] at hz'
    exact (hs.trans_lt hsr).ne (hz'.2.symm.trans hzr)
  have hzp := hp.continuousAt hzi
  have hn : {w ∈ Ω | s < ψ w ∧ ψ w < t} ∈ 𝓝 z := by
    have hs' : s < ψ z := hzr.symm ▸ hsr
    have ht' : ψ z < t := hzr.symm ▸ (lt_min_iff.mp hrt).1
    exact inter_mem hzi (inter_mem (hzp (Ioi_mem_nhds hs')) (hzp (Iio_mem_nhds ht')))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hn
  have hball : 0 < area u (ball z ε) := by
    have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (u x))) :=
      (ENNReal.continuous_ofReal.comp hu.rexp).measurable
    rw [area, withDensity_apply _ measurableSet_ball, setLIntegral_pos_iff hmeas]
    apply lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨z, mem_ball_self hε⟩)
    exact measure_mono fun y' h => ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', h⟩
  have hd : Disjoint {w ∈ Ω | t < ψ w} (ball z ε) :=
    disjoint_left.mpr fun _ hw hw' => (he hw').2.2.not_gt hw.2
  have hm : mass Ω u ψ t + area u (ball z ε) ≤ mass Ω u ψ s := by
    rw [mass, ← measure_union hd measurableSet_ball]
    apply measure_mono
    rintro w (hw | hw)
    · exact ⟨hw.1, hst.trans hw.2⟩
    · exact ⟨(he hw).1, (he hw).2.1⟩
  have ht : mass Ω u ψ t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (falling Ω u ψ hst.le)
  exact lt_of_lt_of_le (by simpa using ENNReal.add_lt_add_left ht hball) hm

private lemma shape_cont (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (hu : Continuous u)
    (hp : ContinuousOn ψ Ω) (ha : {x ∈ Ω | ψ x = a} = frontier Ω)
    (hc : IsPreconnected Ω) (hne : (frontier Ω).Nonempty) :
    Continuous (shape Ω u ψ a) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_order.mpr ⟨fun t ht => (lower_open hab hr u t).mem_nhds ht, ?_⟩
  intro t ht
  obtain ⟨s, hs, hst⟩ := exists_between ht
  have has := (shape_range hab hr u x).1.trans hs.le
  have hm : mass Ω u ψ s ≤ coord x :=
    not_lt.mp fun h => hs.not_gt ((shape_gt hab hr u x has).mpr h)
  rcases eq_or_lt_of_le (show 0 ≤ mass Ω u ψ s from bot_le) with h | h
  · exact Eventually.of_forall fun y => lt_of_le_of_lt
      (not_lt.mp fun h' => ((shape_gt hab hr u y has).mp h').not_ge
        (h ▸ bot_le)) hst
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  have hf : mass Ω u ψ s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hm
  have hx : mass Ω u ψ r < coord x :=
    (strict_loss hu hp ha hc hne has hsr h hf).trans_le hm
  have hn : {y | mass Ω u ψ r < coord y} ∈ 𝓝 x :=
    (isOpen_lt continuous_const coord_cont).mem_nhds hx
  exact Filter.mem_of_superset hn fun y hy => lt_of_le_of_lt
    (not_lt.mp fun h' => (show mass Ω u ψ r < coord y from hy).not_gt
      ((shape_gt hab hr u y (has.trans hsr.le)).mp h')) hrt

private lemma all_levels (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b)) (u : Plane → ℝ)
    (t : ℝ) : mass Ω u ψ t =
    mass (disk (area u Ω)) (fun _ => 0) (shape Ω u ψ a) t := by
  have hv : area (fun _ => 0) = volume := by
    simp only [area, Real.exp_zero, ENNReal.ofReal_one]
    exact withDensity_one
  unfold mass
  rw [hv]
  rcases lt_or_ge t a with ht | ht
  · have he : {x ∈ Ω | t < ψ x} = Ω :=
      Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, ht.trans_le (hr h).1⟩⟩
    have hd : {x ∈ disk (area u Ω) | t < shape Ω u ψ a x} = disk (area u Ω) :=
      Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, ht.trans_le (shape_range hab hr u x).1⟩⟩
    rw [he, hd, disk_area]
  · have hd : {x ∈ disk (area u Ω) | t < shape Ω u ψ a x} = inside (mass Ω u ψ t) := by
      ext x
      change coord x ≤ area u Ω ∧ t < shape Ω u ψ a x ↔ coord x < mass Ω u ψ t
      rw [shape_gt hab hr u x ht]
      exact ⟨fun h => h.2, fun h => ⟨h.le.trans (mass_le Ω u ψ t), h⟩⟩
    rw [hd, inside_area]
    rfl

private lemma bottom (hab : a ≤ b) (hr : MapsTo ψ Ω (Icc a b))
    (ha : {x ∈ Ω | ψ x = a} = frontier Ω) (h : area u (frontier Ω) = 0) :
    {x ∈ disk (area u Ω) | shape Ω u ψ a x = a} = frontier (disk (area u Ω)) := by
  have hm : mass Ω u ψ a = area u Ω := by
    refine le_antisymm (mass_le Ω u ψ a) ?_
    have hi : Ω ⊆ {x ∈ Ω | a < ψ x} ∪ frontier Ω := by
      intro x hx
      rw [← ha]
      rcases (hr hx).1.eq_or_lt with hx' | hx'
      · exact Or.inr ⟨hx, hx'.symm⟩
      · exact Or.inl ⟨hx, hx'⟩
    exact (measure_mono hi).trans ((measure_union_le _ _).trans (by rw [h, add_zero]; exact le_rfl))
  have hc : IsClosed (disk (area u Ω)) := isClosed_le coord_cont continuous_const
  rw [frontier, hc.closure_eq, disk_interior]
  ext x
  refine and_congr_right fun _ => ?_
  change shape Ω u ψ a x = a ↔ ¬coord x < area u Ω
  rw [← hm, ← shape_gt hab hr u x le_rfl, not_lt]
  exact ⟨Eq.le, fun h' => h'.antisymm (shape_range hab hr u x).1⟩

end RadialMass

open RadialMass

theorem OMA.solution : type_of% @OMA.S_mo_475779.main := by
  intro Ω u ψ a b hab hu hp ha hr
  have hd : (0 : Plane) ∈ disk (area u Ω) := by
    simp [disk, coord]
  have hs : IsClosed (disk (area u Ω)) := isClosed_le coord_cont continuous_const
  have := (disk_convex (area u Ω)).contractibleSpace ⟨0, hd⟩
  refine ⟨disk (area u Ω), fun _ => 0, shape Ω u ψ a,
    SimplyConnectedSpace.ofContractible _, hs, hd,
    fun _ _ hx h => (coord_mono h).trans hx, contDiff_const, fun _ _ _ => rfl,
    measurable_of_Ioi fun t => (lower_open hab hr u t).measurableSet, ?_,
    fun x _ => shape_range hab hr u x, ?_, bottom hab hr ha,
    shape_cont hab hr hu.continuous hp.continuousOn ha, fun t => ⟨all_levels hab hr u t, ?_⟩⟩
  · intro x y h
    apply le_of_not_gt
    intro h'
    have hh := (shape_range hab hr u x).1
    have hm := (shape_gt hab hr u y hh).mp h'
    exact lt_irrefl _ ((shape_gt hab hr u x hh).mpr ((coord_mono h).trans_lt hm))
  · intro x hx
    rw [frontier, disk_interior] at hx
    refine le_antisymm (le_of_not_gt fun h => hx.2 ?_) (shape_range hab hr u x).1
    exact ((shape_gt hab hr u x le_rfl).mp h).trans_le (mass_le Ω u ψ a)
  · simp [flux, gradient_fun_const]

end
