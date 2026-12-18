import OMAReductions.R_mo_457124_R1
import Mathlib

/-!
# Compactly supported planar transport

A rectangle homeomorphism fixing its boundary moves a midpoint cut through a family of
curves. A generic slope makes every cut in the family null, so the intermediate value
theorem gives cuts of prescribed mass. Alternating the side on which the mesh is controlled
gives matched subdivisions whose meshes vanish in both planes.
-/

open Set MeasureTheory Filter Function OMA.S_mo_457124
open scoped NNReal ENNReal Topology

namespace OMA.PlanarTransport

noncomputable section

private abbrev Plane := ℝ × ℝ

private structure Rect where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bt : b < t

private def Rect.box (R : Rect) : Set Plane := Icc R.l R.r ×ˢ Icc R.b R.t
private def Rect.inside (R : Rect) : Set Plane := Ioo R.l R.r ×ˢ Ioo R.b R.t

private theorem Rect.compact (R : Rect) : IsCompact R.box := isCompact_Icc.prod isCompact_Icc
private theorem Rect.isOpen (R : Rect) : IsOpen R.inside := isOpen_Ioo.prod isOpen_Ioo
private theorem Rect.interior_box (R : Rect) : interior R.box = R.inside := by
  rw [Rect.box, interior_prod_eq, interior_Icc, interior_Icc]
  rfl
private theorem Rect.closure_inside (R : Rect) : closure R.inside = R.box := by
  rw [Rect.inside, closure_prod_eq, closure_Ioo R.lr.ne, closure_Ioo R.bt.ne]
  rfl
private theorem Rect.inside_subset (R : Rect) : R.inside ⊆ R.box :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
private theorem Rect.inside_nonempty (R : Rect) : R.inside.Nonempty :=
  (nonempty_Ioo.mpr R.lr).prod (nonempty_Ioo.mpr R.bt)

private def Rect.mid (R : Rect) : ℝ := (R.l + R.r) / 2
private def Rect.rad (R : Rect) : ℝ := (R.r - R.l) / 2
private theorem Rect.rad_pos (R : Rect) : 0 < R.rad := by
  unfold Rect.rad
  linarith [R.lr]

private def Rect.half (R : Rect) : Bool → Rect
  | false => ⟨R.l, R.mid, R.b, R.t, by unfold Rect.mid; linarith [R.lr], R.bt⟩
  | true => ⟨R.mid, R.r, R.b, R.t, by unfold Rect.mid; linarith [R.lr], R.bt⟩

private theorem Rect.half_sub (R : Rect) (i : Bool) : (R.half i).box ⊆ R.box := by
  cases i
  · intro x hx
    refine ⟨⟨hx.1.1, hx.1.2.trans ?_⟩, hx.2⟩
    change R.mid ≤ R.r
    unfold Rect.mid
    linarith [R.lr]
  · intro x hx
    refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
    exact le_trans (by change R.l ≤ R.mid; unfold Rect.mid; linarith [R.lr]) hx.1.1

private theorem Rect.union_half (R : Rect) : (R.half false).box ∪ (R.half true).box = R.box := by
  refine Subset.antisymm (union_subset (R.half_sub _) (R.half_sub _)) ?_
  intro x hx
  rcases le_total x.1 R.mid with h | h
  · exact Or.inl ⟨⟨hx.1.1, h⟩, hx.2⟩
  · exact Or.inr ⟨⟨h, hx.1.2⟩, hx.2⟩

private theorem Rect.disj_half (R : Rect) : Disjoint (R.half false).inside (R.half true).inside := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (not_lt_of_ge hy.1.1.le) hx.1.2

private theorem image_eq_of_fixed_compl {e : Plane ≃ₜ Plane} {S : Set Plane}
    (h : ∀ x ∉ S, e x = x) : e '' S = S := by
  have he : e '' Sᶜ = Sᶜ := by
    exact image_congr (fun x hx => h x hx) |>.trans (image_id _)
  change e.toEquiv '' S = S
  calc
    e.toEquiv '' S = (e.toEquiv '' Sᶜ)ᶜ := by rw [e.toEquiv.image_compl, compl_compl]
    _ = S := by change (e '' Sᶜ)ᶜ = S; rw [he, compl_compl]

private theorem fixed_symm {e : Plane ≃ₜ Plane} {S : Set Plane}
    (h : ∀ x ∉ S, e x = x) {x : Plane} (hx : x ∉ S) : e.symm x = x :=
  e.symm_apply_eq.mpr (h x hx).symm

private theorem closedMap_of_fixed {f : Plane → Plane} {R : Rect}
    (hf : Continuous f) (hfix : ∀ x ∉ R.inside, f x = x) : IsClosedMap f := by
  intro S hS
  have he : f '' S = f '' (S ∩ R.box) ∪ (S ∩ R.insideᶜ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases h : y ∈ R.inside
      · exact Or.inl ⟨y, ⟨hy, R.inside_subset h⟩, rfl⟩
      · exact Or.inr (by rw [hfix y h]; exact ⟨hy, h⟩)
    · rintro (⟨y, hy, rfl⟩ | ⟨hx, h⟩)
      · exact ⟨y, hy.1, rfl⟩
      · exact ⟨x, hx, hfix x h⟩
  rw [he]
  exact ((R.compact.inter_left hS).image hf).isClosed.union (hS.inter R.isOpen.isClosed_compl)

private def squash (x : ℝ) : ℝ := x / (1 + |x|)
private def stretch (x : ℝ) : ℝ := x / (1 - |x|)

private theorem abs_squash (x : ℝ) : |squash x| = |x| / (1 + |x|) := by
  rw [squash, abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]

private theorem squash_bound (x : ℝ) : |squash x| < 1 := by
  rw [abs_squash, div_lt_one (by positivity)]
  linarith

private theorem squash_small (x : ℝ) : |squash x| ≤ |x| := by
  rw [abs_squash, div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg x]

private theorem squash_mono : StrictMono squash := by
  apply strictMono_of_odd_strictMonoOn_nonneg
  · intro x
    simp [squash, neg_div]
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    simp only [squash, abs_of_nonneg hx', abs_of_nonneg hy']
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private theorem squash_stretch {x : ℝ} (hx : |x| < 1) : squash (stretch x) = x := by
  have hp : 0 < 1 - |x| := sub_pos.mpr hx
  rw [squash, stretch, abs_div, abs_of_pos hp]
  field_simp
  ring

private def Rect.weight (R : Rect) (y : ℝ) : ℝ := max 0 (min (y - R.b) (R.t - y))
private def Rect.tent (R : Rect) (x : ℝ) : ℝ := max 0 (R.rad - |x - R.mid|)
private def Rect.curve (R : Rect) (a b y : ℝ) : ℝ :=
  R.mid + squash ((a + b * y) * R.weight y) * R.rad
private def Rect.slide (R : Rect) (a b : ℝ) (z : Plane) : Plane :=
  (z.1 + squash ((a + b * z.2) * R.weight z.2) * R.tent z.1, z.2)

private theorem Rect.weight_pos {R : Rect} {y : ℝ} (hy : y ∈ Ioo R.b R.t) :
    0 < R.weight y := by
  exact lt_max_of_lt_right (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))

private theorem Rect.tent_le (R : Rect) (x : ℝ) : R.tent x ≤ R.rad :=
  max_le R.rad_pos.le (sub_le_self _ (abs_nonneg _))

private theorem Rect.tent_lip (R : Rect) (x y : ℝ) : |R.tent x - R.tent y| ≤ |x - y| := by
  have h₁ : (R.rad - |x - R.mid|) - (R.rad - |y - R.mid|) =
      -(|x - R.mid| - |y - R.mid|) := by ring
  have h₂ : (x - R.mid) - (y - R.mid) = x - y := by ring
  calc
    |R.tent x - R.tent y| ≤ max |(0 : ℝ) - 0|
        |(R.rad - |x - R.mid|) - (R.rad - |y - R.mid|)| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = ‖|x - R.mid| - |y - R.mid|‖ := by
      rw [sub_self, abs_zero, h₁, abs_neg, max_eq_right (abs_nonneg _), Real.norm_eq_abs]
    _ ≤ |x - y| := by
      simpa only [Real.norm_eq_abs, h₂] using abs_abs_sub_abs_le_abs_sub (x - R.mid) (y - R.mid)

private theorem Rect.slide_mono (R : Rect) (a b y : ℝ) :
    StrictMono (fun x => (R.slide a b (x,y)).1) := by
  intro x z hxz
  let c := squash ((a + b * y) * R.weight y)
  have hc := squash_bound ((a + b * y) * R.weight y)
  have h : |R.tent x - R.tent z| ≤ z - x := by
    simpa [abs_of_neg (sub_neg.mpr hxz)] using R.tent_lip x z
  have hb : |c * (R.tent x - R.tent z)| < z - x := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (sub_pos.mpr hxz) hc)
  change x + c * R.tent x < z + c * R.tent z
  have := (abs_lt.mp hb).2
  rw [mul_sub] at this
  linarith

private theorem Rect.slide_fixed (R : Rect) (a b : ℝ) (z : Plane) (hz : z ∉ R.inside) :
    R.slide a b z = z := by
  change ¬ ((R.l < z.1 ∧ z.1 < R.r) ∧ (R.b < z.2 ∧ z.2 < R.t)) at hz
  have hz' : z.1 ≤ R.l ∨ R.r ≤ z.1 ∨ z.2 ≤ R.b ∨ R.t ≤ z.2 := by
    by_contra! h
    exact hz ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
  have ht : z.1 ≤ R.l ∨ R.r ≤ z.1 → R.tent z.1 = 0 := by
    intro h
    apply max_eq_left
    unfold Rect.rad Rect.mid
    rcases h with h | h
    · linarith [neg_le_abs (z.1 - (R.l + R.r) / 2)]
    · linarith [le_abs_self (z.1 - (R.l + R.r) / 2)]
  have hw : z.2 ≤ R.b ∨ R.t ≤ z.2 → R.weight z.2 = 0 := by
    intro h
    apply max_eq_left
    rcases h with h | h
    · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
    · exact (min_le_right _ _).trans (sub_nonpos.mpr h)
  rcases hz' with h | h | h | h
  · simp [Rect.slide, ht (Or.inl h)]
  · simp [Rect.slide, ht (Or.inr h)]
  · simp [Rect.slide, hw (Or.inl h), squash]
  · simp [Rect.slide, hw (Or.inr h), squash]

private theorem Rect.slide_continuous (R : Rect) (a b : ℝ) : Continuous (R.slide a b) := by
  unfold Rect.slide Rect.weight Rect.tent squash
  have h : Continuous fun z : Plane => 1 + |(a + b * z.2) * max 0 (min (z.2 - R.b) (R.t - z.2))| := by fun_prop
  have h' : Continuous fun z : Plane => (a + b * z.2) * max 0 (min (z.2 - R.b) (R.t - z.2)) := by fun_prop
  exact (continuous_fst.add ((h'.div h fun _ => by positivity).mul (by fun_prop))).prodMk continuous_snd

private def Rect.move (R : Rect) (a b : ℝ) : Plane ≃ₜ Plane := by
  refine (Equiv.ofBijective (R.slide a b) ⟨?_, ?_⟩).toHomeomorphOfContinuousClosed
    (R.slide_continuous a b) (closedMap_of_fixed (R.slide_continuous a b) (R.slide_fixed a b))
  · intro x y he
    have hy : x.2 = y.2 := @congrArg Plane ℝ (R.slide a b x) (R.slide a b y) Prod.snd he
    have hx := congrArg (fun z : Plane => z.1) he
    apply Prod.ext _ hy
    apply (R.slide_mono a b x.2).injective
    change (R.slide a b x).1 = (R.slide a b (y.1,x.2)).1
    simpa only [hy] using hx
  · intro z
    by_cases hz : z ∈ R.inside
    · have hL : R.slide a b (R.l,z.2) = (R.l,z.2) :=
        R.slide_fixed a b _ (fun h => lt_irrefl _ h.1.1)
      have hR : R.slide a b (R.r,z.2) = (R.r,z.2) :=
        R.slide_fixed a b _ (fun h => lt_irrefl _ h.1.2)
      have hc : Continuous (fun x : ℝ => (R.slide a b (x,z.2)).1) :=
        continuous_fst.comp ((R.slide_continuous a b).comp (continuous_id.prodMk continuous_const))
      have hm : z.1 ∈ Icc (R.slide a b (R.l,z.2)).1 (R.slide a b (R.r,z.2)).1 := by
        rw [hL, hR]
        exact ⟨hz.1.1.le, hz.1.2.le⟩
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc R.lr.le hc.continuousOn hm
      exact ⟨(x,z.2), Prod.ext hx rfl⟩
    · exact ⟨z, R.slide_fixed a b z hz⟩

private theorem Rect.move_fixed (R : Rect) (a b : ℝ) (z : Plane) (hz : z ∉ R.inside) :
    R.move a b z = z := R.slide_fixed a b z hz

private theorem Rect.left_image (R : Rect) (a b : ℝ) :
    R.move a b '' (R.half false).box = R.box ∩ {z | z.1 ≤ R.curve a b z.2} := by
  have hS : R.move a b '' R.box = R.box :=
    image_eq_of_fixed_compl fun x hx => R.move_fixed a b x (fun h => hx (R.inside_subset h))
  have hm (y : ℝ) : (R.slide a b (R.mid,y)).1 = R.curve a b y := by
    simp [Rect.slide, Rect.curve, Rect.tent, max_eq_right R.rad_pos.le]
  ext z
  obtain ⟨x, rfl⟩ := (R.move a b).surjective z
  rw [(R.move a b).injective.mem_set_image, mem_inter_iff]
  have hbox : R.move a b x ∈ R.box ↔ x ∈ R.box := by
    calc
      R.move a b x ∈ R.box ↔ R.move a b x ∈ R.move a b '' R.box := by rw [hS]
      _ ↔ x ∈ R.box := (R.move a b).injective.mem_set_image
  rw [hbox]
  change x ∈ (R.half false).box ↔ x ∈ R.box ∧ (R.slide a b x).1 ≤ R.curve a b x.2
  rw [← hm, (R.slide_mono a b x.2).le_iff_le]
  exact ⟨fun h => ⟨R.half_sub false h, h.1.2⟩,
    fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩

private theorem Rect.half_frontier (R : Rect) (a b : ℝ) (i : Bool) :
    R.move a b '' ((R.half i).box \ (R.half i).inside) ⊆
      (R.box \ R.inside) ∪ (R.inside ∩ {z | z.1 = R.curve a b z.2}) := by
  rintro z ⟨x, hx, rfl⟩
  by_cases h : x ∈ R.inside
  · have hm : x.1 = R.mid := by
      cases i
      · exact le_antisymm hx.1.1.2 (le_of_not_gt fun h' => hx.2 ⟨⟨h.1.1, h'⟩, h.2⟩)
      · exact le_antisymm (le_of_not_gt fun h' => hx.2 ⟨⟨h', h.1.2⟩, h.2⟩) hx.1.1.1
    have he := image_eq_of_fixed_compl (R.move_fixed a b)
    refine Or.inr ⟨?_, ?_⟩
    · rw [← he]
      exact mem_image_of_mem _ h
    · change (R.slide a b x).1 = R.curve a b x.2
      simp [Rect.slide, Rect.curve, Rect.tent, hm, max_eq_right R.rad_pos.le]
  · rw [R.move_fixed a b x h]
    exact Or.inl ⟨R.half_sub i hx.1, h⟩

/-- The horizontal coordinate in which the interior cuts are straight lines. -/
private def Rect.score (R : Rect) (z : Plane) : ℝ :=
  stretch ((z.1 - R.mid) / R.rad) / R.weight z.2

private theorem Rect.score_measurable (R : Rect) : Measurable R.score := by
  unfold Rect.score stretch Rect.weight
  fun_prop

private theorem Rect.score_recover {R : Rect} {z : Plane} (hz : z ∈ R.inside) :
    R.mid + squash (R.score z * R.weight z.2) * R.rad = z.1 := by
  have hp := R.rad_pos
  have hw := R.weight_pos hz.2
  have hnorm : |(z.1 - R.mid) / R.rad| < 1 := by
    rw [abs_div, abs_of_pos hp, div_lt_one hp, abs_lt]
    obtain ⟨hl, hr⟩ := hz.1
    unfold Rect.mid Rect.rad
    constructor <;> linarith
  unfold Rect.score
  rw [div_mul_cancel₀ _ hw.ne', squash_stretch hnorm, div_mul_cancel₀ _ hp.ne']
  ring

private theorem Rect.le_curve_iff {R : Rect} {z : Plane} (hz : z ∈ R.inside) (a b : ℝ) :
    z.1 ≤ R.curve a b z.2 ↔ R.score z - b * z.2 ≤ a := by
  calc
    z.1 ≤ R.curve a b z.2 ↔
        squash (R.score z * R.weight z.2) ≤ squash ((a + b * z.2) * R.weight z.2) := by
      conv_lhs => lhs; rw [← R.score_recover hz]
      exact (add_le_add_iff_left _).trans (mul_le_mul_iff_left₀ R.rad_pos)
    _ ↔ R.score z - b * z.2 ≤ a := by
      rw [squash_mono.le_iff_le, mul_le_mul_iff_left₀ (R.weight_pos hz.2), sub_le_iff_le_add]

private theorem Rect.eq_curve_iff {R : Rect} {z : Plane} (hz : z ∈ R.inside) (a b : ℝ) :
    z.1 = R.curve a b z.2 ↔ R.score z - b * z.2 = a := by
  constructor
  · intro h
    have he : squash (R.score z * R.weight z.2) = squash ((a + b * z.2) * R.weight z.2) := by
      apply mul_right_cancel₀ R.rad_pos.ne'
      have hrec := R.score_recover hz
      unfold Rect.curve at h
      linarith
    have := mul_right_cancel₀ (R.weight_pos hz.2).ne' (squash_mono.injective he)
    linarith
  · intro h
    have he : a + b * z.2 = R.score z := by linarith
    rw [Rect.curve, he, R.score_recover hz]

private def Rect.cutCurve (R : Rect) (p : ℝ × ℝ) : Set Plane :=
  R.inside ∩ {z | z.1 = R.curve p.1 p.2 z.2}

private theorem Rect.measurable_curve (R : Rect) (p : ℝ × ℝ) : MeasurableSet (R.cutCurve p) := by
  have hc : Continuous (fun z : Plane => R.curve p.1 p.2 z.2) := by
    unfold Rect.curve Rect.weight squash
    apply continuous_const.add
    apply Continuous.mul_const
    refine Continuous.div (by fun_prop) (by fun_prop) fun _ => ?_
    positivity
  exact R.isOpen.measurableSet.inter (isClosed_eq continuous_fst hc).measurableSet

/-- Two distinct cuts intersect in at most one interior point. The positive-mass cuts are
therefore countable, so their slopes can be avoided in any open interval. -/
private theorem Rect.goodSlopes (μ : Measure Plane) [NullSingletonClass μ] (R : Rect)
    (hf : μ R.box ≠ ∞) :
    ∀ {a b : ℝ}, a < b → ∃ k ∈ Ioo a b, ∀ s, μ (R.cutCurve (s,k)) = 0 := by
  have hd : Pairwise (AEDisjoint μ on R.cutCurve) := by
    intro p q hpq
    have uniq : (R.cutCurve p ∩ R.cutCurve q).Subsingleton := by
      intro x hx y hy
      have hxb := (R.eq_curve_iff hx.1.1 p.1 p.2).mp hx.1.2
      have hxc := (R.eq_curve_iff hx.2.1 q.1 q.2).mp hx.2.2
      have hyb := (R.eq_curve_iff hy.1.1 p.1 p.2).mp hy.1.2
      have hyc := (R.eq_curve_iff hy.2.1 q.1 q.2).mp hy.2.2
      have hne : p.2 ≠ q.2 := by
        intro he
        exact hpq (Prod.ext (by linarith [congrArg (fun w : ℝ => w * x.2) he]) he)
      have hxy : x.2 = y.2 := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (p.2 - q.2) * (x.2 - y.2) = 0 by nlinarith)).resolve_left
        exact sub_ne_zero.mpr hne
      exact Prod.ext (hx.1.2.trans ((congrArg (R.curve p.1 p.2) hxy).trans hy.1.2.symm)) hxy
    exact uniq.countable.measure_zero μ
  have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ
    (fun p => (R.measurable_curve p).nullMeasurableSet) hd
    (ne_top_of_le_ne_top hf (measure_mono (iUnion_subset fun _ => inter_subset_left.trans R.inside_subset)))
  have hproj := (hc.image Prod.snd).dense_compl ℝ
  intro a b hab
  obtain ⟨k, hk₁, hk₂⟩ := hproj.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨k, hk₁, fun s => nonpos_iff_eq_zero.mp (not_lt.mp fun hp => ?_)⟩
  exact hk₂ ⟨(s,k), hp, rfl⟩

private theorem cdf_value (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    {m : ℝ≥0∞} (hm : 0 < m) (hM : m < ν univ) :
    ∃ a : ℝ, ν (Iic a) = m := by
  let F : ℝ → ℝ := fun a => ν.real (Iic a)
  have hmono : Monotone F := fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  have hdiff {a b : ℝ} (hab : a ≤ b) : F b - F a = ν.real (Ioc a b) := by
    have he : Iic b \ Iic a = Ioc a b := by ext x; simp [and_comm]
    rw [← he, measureReal_sdiff (μ := ν) (Iic_subset_Iic.mpr hab) measurableSet_Iic]
  have hc : Continuous F := by
    rw [Metric.continuous_iff]
    intro a ε hε
    have hlim : Tendsto (fun r : ℝ => ν.real (Icc (a-r) (a+r))) (𝓝 0) (𝓝 0) := by
      simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Icc ν a)
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hε))
    have hδ' : ν.real (Icc (a-δ/2) (a+δ/2)) < ε := hsmall (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    refine ⟨δ/2, by positivity, fun b hb => ?_⟩
    rw [Real.dist_eq, abs_lt] at hb
    rw [Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hab)), hdiff hab]
      refine lt_of_le_of_lt (measureReal_mono ?_) hδ'
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, hb.2]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hba)), neg_sub, hdiff hba]
      refine lt_of_le_of_lt (measureReal_mono ?_) hδ'
      intro x hx
      exact ⟨by linarith [hx.1, hb.1], by linarith [hx.2]⟩
  have hInf : (⋂ a : ℝ, Iic a) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false]
    exact fun h => (not_le_of_gt (sub_lt_self x zero_lt_one)) (h (x-1))
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot (fun a : ℝ => (measurableSet_Iic (a := a)).nullMeasurableSet)
      (μ := ν) monotone_Iic ⟨0, measure_ne_top _ _⟩
    rw [hInf, measure_empty] at h
    simpa only [F, measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have htop : Tendsto F atTop (𝓝 (ν univ).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)
  have hm' := ENNReal.toReal_pos hm.ne' (hM.trans_le le_top).ne
  have hM' := (ENNReal.toReal_lt_toReal (hM.trans_le le_top).ne (measure_ne_top ν univ)).mpr hM
  obtain ⟨l, hl⟩ := (hbot.eventually (gt_mem_nhds hm')).exists
  obtain ⟨r, hr⟩ := (htop.eventually (lt_mem_nhds hM')).exists
  have hlr : l ≤ r := le_of_not_gt fun h => (not_lt_of_ge (hmono h.le)) (hl.trans hr)
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc hlr hc.continuousOn ⟨hl.le, hr.le⟩
  exact ⟨a, (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (hM.trans_le le_top).ne).mp ha⟩

private def GoodSplit (μ : Measure Plane) (R : Rect) (e : Plane ≃ₜ Plane) : Prop :=
  (∀ x ∉ R.inside, e x = x) ∧
  ∀ i, μ (e '' ((R.half i).box \ (R.half i).inside)) = 0

private theorem Rect.goodMove (μ : Measure Plane) (R : Rect) (hbd : μ (R.box \ R.inside) = 0)
    {a b : ℝ} (h : μ (R.cutCurve (a,b)) = 0) : GoodSplit μ R (R.move a b) :=
  ⟨R.move_fixed a b, fun i => measure_mono_null (R.half_frontier a b i) (measure_union_null hbd h)⟩

private theorem near_split (μ : Measure Plane) [NullSingletonClass μ] (R : Rect)
    (hf : μ R.box ≠ ∞) (hbd : μ (R.box \ R.inside) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Plane ≃ₜ Plane, GoodSplit μ R e ∧ ∀ z, dist (e z) z < ε := by
  let W := |R.b| + |R.t| + 1
  let M := W * (R.t - R.b) * R.rad
  have hW : 0 < W := by dsimp [W]; positivity
  have hbt : 0 < R.t - R.b := sub_pos.mpr R.bt
  have hM : 0 < M := mul_pos (mul_pos hW hbt) R.rad_pos
  obtain ⟨k, hk, hnull⟩ := R.goodSlopes μ hf (div_pos hε (by linarith : 0 < M + 1))
  have hk₀ : 0 ≤ k := hk.1.le
  refine ⟨R.move 0 k, R.goodMove μ hbd (hnull 0), fun z => ?_⟩
  by_cases hz : z ∈ R.inside
  · have hy : |z.2| ≤ W := by
      rw [abs_le]
      obtain ⟨hl, hr⟩ := hz.2
      dsimp [W]
      constructor <;> linarith [abs_nonneg R.b, abs_nonneg R.t, neg_le_abs R.b, le_abs_self R.t]
    have hw₀ : 0 ≤ R.weight z.2 := le_max_left _ _
    have hw : R.weight z.2 ≤ R.t - R.b := by
      refine max_le hbt.le ((min_le_left _ _).trans ?_)
      exact sub_le_sub_right hz.2.2.le _
    have ht₀ : 0 ≤ R.tent z.1 := le_max_left _ _
    change dist (R.slide 0 k z) z < ε
    rw [show z = (z.1,z.2) from rfl, Rect.slide, dist_prod_same_right, Real.dist_eq, add_sub_cancel_left,
      abs_mul, abs_of_nonneg ht₀, zero_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (squash_small _) ht₀) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hk.1.le, abs_of_nonneg hw₀]
    calc
      k * |z.2| * R.weight z.2 * R.tent z.1 ≤ k * W * (R.t - R.b) * R.rad := by gcongr; exact R.tent_le _
      _ = k * M := by dsimp [M]; ring
      _ < ε := by have := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hk.2; nlinarith [hk.1]
  · rwa [R.move_fixed 0 k z hz, dist_self]

private theorem mass_split (μ : Measure Plane) [NullSingletonClass μ] (R : Rect)
    (hf : μ R.box ≠ ∞) (hbd : μ (R.box \ R.inside) = 0)
    {m : ℝ≥0∞} (hm : 0 < m) (hM : m < μ R.box) :
    ∃ e : Plane ≃ₜ Plane, GoodSplit μ R e ∧ μ (e '' (R.half false).box) = m := by
  obtain ⟨k, _, hk⟩ := R.goodSlopes μ hf zero_lt_one
  let T : Plane → ℝ := fun z => R.score z - k * z.2
  have hT : Measurable T := R.score_measurable.sub (measurable_const.mul measurable_snd)
  let ν := (μ.restrict R.inside).map T
  have hR : μ R.inside = μ R.box := by
    simpa [inter_eq_right.mpr R.inside_subset, hbd] using
      (measure_inter_add_sdiff (μ := μ) R.box R.isOpen.measurableSet)
  have : IsFiniteMeasure (μ.restrict R.inside) := isFiniteMeasure_restrict.mpr (hR.trans_ne hf)
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have : NullSingletonClass ν := ⟨fun a => by
    rw [Measure.map_apply hT (measurableSet_singleton a),
      Measure.restrict_apply (hT (measurableSet_singleton a))]
    have he : T ⁻¹' {a} ∩ R.inside = R.cutCurve (a,k) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        exact ⟨hz', (R.eq_curve_iff hz' a k).mpr hz⟩
      · rintro ⟨hz', hz⟩
        exact ⟨(R.eq_curve_iff hz' a k).mp hz, hz'⟩
    rw [he, hk]⟩
  have hν : ν univ = μ R.box := by
    rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, hR]
  obtain ⟨a, ha⟩ := cdf_value ν hm (hν.symm ▸ hM)
  refine ⟨R.move a k, R.goodMove μ hbd (hk a), ?_⟩
  have he : (T ⁻¹' Iic a) ∩ R.inside = (R.move a k '' (R.half false).box) ∩ R.inside := by
    rw [R.left_image]
    ext z
    constructor
    · rintro ⟨hz, hi⟩
      exact ⟨⟨R.inside_subset hi, (R.le_curve_iff hi a k).mpr hz⟩, hi⟩
    · rintro ⟨⟨_, hz⟩, hi⟩
      exact ⟨(R.le_curve_iff hi a k).mp hz, hi⟩
  change Measure.map T _ _ = _ at ha
  rw [Measure.map_apply hT measurableSet_Iic, Measure.restrict_apply (hT measurableSet_Iic), he] at ha
  rw [← ha]
  have hadd := measure_inter_add_sdiff (μ := μ) (R.move a k '' (R.half false).box) R.isOpen.measurableSet
  have hS : R.move a k '' R.box = R.box :=
    image_eq_of_fixed_compl fun x hx => R.move_fixed a k x (fun h => hx (R.inside_subset h))
  have hn : μ ((R.move a k '' (R.half false).box) \ R.inside) = 0 :=
    measure_mono_null (sdiff_subset_sdiff (hS ▸ image_mono (R.half_sub false)) Subset.rfl) hbd
  rwa [hn, add_zero, eq_comm] at hadd


private def pull (μ : Measure Plane) (e : Plane ≃ₜ Plane) : Measure Plane :=
  μ.map e.symm

private theorem pull_apply (μ : Measure Plane) (e : Plane ≃ₜ Plane) {S : Set Plane}
    (hS : MeasurableSet S) : pull μ e S = μ (e '' S) := by
  rw [pull, Measure.map_apply e.symm.continuous.measurable hS]
  exact congrArg μ (e.toEquiv.image_eq_preimage_symm S).symm

private instance pull_finite (μ : Measure Plane) [IsFiniteMeasureOnCompacts μ]
    (e : Plane ≃ₜ Plane) : IsFiniteMeasureOnCompacts (pull μ e) :=
  ⟨fun S hS => by
    rw [pull_apply μ e hS.isClosed.measurableSet]
    exact (hS.image e.continuous).measure_lt_top⟩

private instance pull_positive (μ : Measure Plane) [Measure.IsOpenPosMeasure μ]
    (e : Plane ≃ₜ Plane) : Measure.IsOpenPosMeasure (pull μ e) :=
  e.symm.continuous.isOpenPosMeasure_map e.symm.surjective

private instance pull_singleton (μ : Measure Plane) [NullSingletonClass μ]
    (e : Plane ≃ₜ Plane) : NullSingletonClass (pull μ e) :=
  ⟨fun x => by rw [pull_apply μ e (measurableSet_singleton x), image_singleton, measure_singleton]⟩

private theorem fixed_box {R : Rect} {e : Plane ≃ₜ Plane} (he : ∀ x ∉ R.inside, e x = x) :
    e '' R.box = R.box :=
  image_eq_of_fixed_compl fun x hx => he x (fun h => hx (R.inside_subset h))

private theorem fixed_uniform {R : Rect} {f : Plane → Plane} (hf : Continuous f)
    (hfix : ∀ x ∉ R.inside, f x = x) : UniformContinuous f := by
  have hc : HasCompactSupport (fun x => f x - x) := by
    refine IsCompact.of_isClosed_subset R.compact isClosed_closure (closure_minimal ?_ R.compact.isClosed)
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (hfix x (fun h => hn (R.inside_subset h))))
  have hu := hc.uniformContinuous_of_continuous (hf.sub continuous_id)
  simpa only [id_eq, sub_add_cancel] using hu.add uniformContinuous_id

private theorem GoodSplit.sum_boxes {μ : Measure Plane} {R : Rect} {e : Plane ≃ₜ Plane}
    (h : GoodSplit μ R e) :
    μ (e '' (R.half false).box) + μ (e '' (R.half true).box) = μ R.box := by
  have hi : e '' (R.half false).box ∩ e '' (R.half true).box ⊆
      e '' ((R.half false).box \ (R.half false).inside) := by
    rw [← image_inter e.injective]
    apply image_mono
    intro x hx
    exact ⟨hx.1, fun h' => (not_lt_of_ge hx.2.1.1) h'.1.2⟩
  have hd : AEDisjoint μ (e '' (R.half false).box) (e '' (R.half true).box) :=
    measure_mono_null hi (h.2 false)
  rw [← measure_union₀ ((R.half true).compact.image e.continuous).isClosed.measurableSet.nullMeasurableSet hd,
    ← image_union, R.union_half, fixed_box h.1]

private def Rect.orient (R : Rect) : Bool → Rect
  | false => R
  | true => ⟨R.b, R.t, R.l, R.r, R.bt, R.lr⟩

private def flipAxis : Bool → (Plane ≃ₜ Plane)
  | false => Homeomorph.refl _
  | true => Homeomorph.prodComm ℝ ℝ

private theorem flip_flip (d : Bool) (x : Plane) : flipAxis d (flipAxis d x) = x := by
  cases d <;> rfl

private theorem flip_image_flip (d : Bool) (A : Set Plane) : flipAxis d '' (flipAxis d '' A) = A := by
  rw [← image_comp]
  exact (funext (flip_flip d) : (flipAxis d : Plane → Plane) ∘ flipAxis d = id) ▸ image_id A

private theorem flip_dist (d : Bool) (x y : Plane) :
    dist (flipAxis d x) (flipAxis d y) = dist x y := by
  cases d
  · rfl
  · change max (dist x.2 y.2) (dist x.1 y.1) = _
    rw [Prod.dist_eq, max_comm]

private theorem orient_box (R : Rect) (d : Bool) : flipAxis d '' (R.orient d).box = R.box := by
  change (flipAxis d).toEquiv '' (R.orient d).box = R.box
  rw [(flipAxis d).toEquiv.image_eq_preimage_symm]
  cases d
  · rfl
  · ext x
    change (x.2 ∈ Icc R.b R.t ∧ x.1 ∈ Icc R.l R.r) ↔ _
    exact and_comm

private theorem orient_inside (R : Rect) (d : Bool) :
    flipAxis d '' (R.orient d).inside = R.inside := by
  rw [← (R.orient d).interior_box, ← R.interior_box,
    (flipAxis d).image_interior, orient_box]

private def Rect.cut (R : Rect) (d i : Bool) : Rect :=
  ((R.orient d).half i).orient d

private theorem Rect.cut_box (R : Rect) (d i : Bool) :
    flipAxis d '' (R.cut d i).box = ((R.orient d).half i).box := orient_box _ _

private theorem Rect.cut_inside_eq (R : Rect) (d i : Bool) :
    flipAxis d '' (R.cut d i).inside = ((R.orient d).half i).inside := orient_inside _ _

private theorem Rect.cut_sub (R : Rect) (d i : Bool) : (R.cut d i).box ⊆ R.box := by
  intro x hx
  have he := mem_image_of_mem (flipAxis d) hx
  rw [R.cut_box] at he
  have h := mem_image_of_mem (flipAxis d) ((R.orient d).half_sub i he)
  rwa [flip_flip, orient_box] at h

private theorem Rect.cut_inside (R : Rect) (d i : Bool) : (R.cut d i).inside ⊆ R.inside := by
  rw [← (R.cut d i).interior_box, ← R.interior_box]
  exact interior_mono (R.cut_sub d i)

private theorem Rect.union_cut (R : Rect) (d : Bool) :
    (R.cut d false).box ∪ (R.cut d true).box = R.box := by
  apply (flipAxis d).injective.image_injective
  rw [image_union, R.cut_box, R.cut_box, (R.orient d).union_half, ← orient_box R d,
    flip_image_flip]

private theorem Rect.disj_cut (R : Rect) (d : Bool) :
    Disjoint (R.cut d false).inside (R.cut d true).inside := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' := mem_image_of_mem (flipAxis d) hx
  have hy' := mem_image_of_mem (flipAxis d) hy
  rw [R.cut_inside_eq] at hx' hy'
  exact Set.disjoint_left.mp ((R.orient d).disj_half) hx' hy'

private def Rect.width (R : Rect) : ℝ := R.r - R.l
private def Rect.height (R : Rect) : ℝ := R.t - R.b

private theorem Rect.cut_width (R : Rect) (d i : Bool) :
    (R.cut d i).width = if d then R.width else R.width/2 := by
  cases d <;> cases i <;> dsimp [Rect.cut, Rect.orient, Rect.half, Rect.width, Rect.mid] <;> ring

private theorem Rect.cut_height (R : Rect) (d i : Bool) :
    (R.cut d i).height = if d then R.height/2 else R.height := by
  cases d <;> cases i <;> dsimp [Rect.cut, Rect.orient, Rect.half, Rect.height, Rect.mid] <;> ring

private theorem Rect.dist_le {R : Rect} {x y : Plane} (hx : x ∈ R.box) (hy : y ∈ R.box)
    {w h : ℝ} (hw : R.width ≤ w) (hh : R.height ≤ h) :
    dist x y ≤ max w h := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h₁ : |x.1 - y.1| ≤ R.width := by
    unfold Rect.width
    exact abs_le.mpr ⟨by linarith [hx.1.1,hy.1.2], by linarith [hx.1.2,hy.1.1]⟩
  have h₂ : |x.2 - y.2| ≤ R.height := by
    unfold Rect.height
    exact abs_le.mpr ⟨by linarith [hx.2.1,hy.2.2], by linarith [hx.2.2,hy.2.1]⟩
  exact max_le_max (h₁.trans hw) (h₂.trans hh)

private def GoodCut (μ : Measure Plane) (R : Rect) (d : Bool) (e : Plane ≃ₜ Plane) : Prop :=
  (∀ x ∉ R.inside, e x = x) ∧
  ∀ i, μ (e '' ((R.cut d i).box \ (R.cut d i).inside)) = 0

private theorem split_pair (μ ν : Measure Plane)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν]
    (R : Rect) (d : Bool) (hμ : μ (R.box \ R.inside) = 0) (hν : ν (R.box \ R.inside) = 0)
    (heq : μ R.box = ν R.box) {ε : ℝ} (hε : 0 < ε) :
    ∃ e f : Plane ≃ₜ Plane, GoodCut μ R d e ∧ GoodCut ν R d f ∧
      (∀ i, μ (e '' (R.cut d i).box) = ν (f '' (R.cut d i).box)) ∧ ∀ z, dist (e z) z < ε := by
  let s := flipAxis d
  let Q := R.orient d
  have hpre : s '' (Q.box \ Q.inside) = R.box \ R.inside := by
    rw [image_sdiff s.injective, orient_box, orient_inside]
  have hb₁ : pull μ s (Q.box \ Q.inside) = 0 := by
    rwa [pull_apply _ _ (Q.compact.isClosed.measurableSet.diff Q.isOpen.measurableSet), hpre]
  have hb₂ : pull ν s (Q.box \ Q.inside) = 0 := by
    rwa [pull_apply _ _ (Q.compact.isClosed.measurableSet.diff Q.isOpen.measurableSet), hpre]
  have heq' : pull μ s Q.box = pull ν s Q.box := by
    rwa [pull_apply _ _ Q.compact.isClosed.measurableSet,
      pull_apply _ _ Q.compact.isClosed.measurableSet, orient_box]
  obtain ⟨e, he, hd⟩ := near_split (pull μ s) Q Q.compact.measure_ne_top hb₁ hε
  let m := pull μ s (e '' (Q.half false).box)
  have hpos (i : Bool) : 0 < pull μ s (e '' (Q.half i).box) := by
    refine lt_of_lt_of_le ((e.isOpenMap _ (Q.half i).isOpen).measure_pos _ ?_)
      (measure_mono (image_mono (Q.half i).inside_subset))
    exact (Q.half i).inside_nonempty.image e
  have hm := he.sum_boxes
  have hleft : m ≠ ∞ := ((Q.half false).compact.image e.continuous).measure_ne_top
  have hr : m < pull ν s Q.box := by
    rw [← heq', ← hm]
    exact ENNReal.lt_add_right hleft (hpos true).ne'
  obtain ⟨f, hf, heq₀⟩ := mass_split (pull ν s) Q Q.compact.measure_ne_top hb₂ (hpos false) hr
  have heq_all (i : Bool) :
      pull μ s (e '' (Q.half i).box) = pull ν s (f '' (Q.half i).box) := by
    cases i
    · exact heq₀.symm
    · apply (ENNReal.add_right_inj hleft).mp
      rw [hm, heq', ← hf.sum_boxes, heq₀]
  let wrap (e : Plane ≃ₜ Plane) := (s.trans e).trans s
  have hi (a : Plane ≃ₜ Plane) (A : Set Plane) :
      wrap a '' A = s '' (a '' (s '' A)) := by
    change (s ∘ a ∘ s) '' A = _
    rw [image_comp, image_comp]
  have hw (τ : Measure Plane) (a : Plane ≃ₜ Plane) (ha : GoodSplit (pull τ s) Q a) :
      GoodCut τ R d (wrap a) := by
    constructor
    · intro x hx
      have hh : s x ∉ Q.inside := by
        intro h
        have h' := mem_image_of_mem s h
        rw [orient_inside] at h'
        apply hx
        rwa [show s (s x) = x from flip_flip d x] at h'
      change s (a (s x)) = x
      rw [ha.1 _ hh]
      exact flip_flip d x
    · intro i
      have h := ha.2 i
      rw [pull_apply _ _ (a.measurableEmbedding.measurableSet_image'
        ((Q.half i).compact.isClosed.measurableSet.diff (Q.half i).isOpen.measurableSet))] at h
      rw [hi, image_sdiff s.injective]
      simpa only [s, R.cut_box, R.cut_inside_eq] using h
  refine ⟨wrap e, wrap f, hw μ e he, hw ν f hf, fun i => ?_, fun z => ?_⟩
  · have h := heq_all i
    rw [pull_apply _ _ ((Q.half i).compact.image e.continuous).isClosed.measurableSet,
      pull_apply _ _ ((Q.half i).compact.image f.continuous).isClosed.measurableSet] at h
    rw [hi, hi]
    simpa only [s, R.cut_box] using h
  · change dist (s (e (s z))) z < ε
    calc
      dist (s (e (s z))) z = dist (s (e (s z))) (s (s z)) := by rw [show s (s z) = z from flip_flip d z]
      _ = dist (e (s z)) (s z) := flip_dist _ _ _
      _ < ε := hd _

private structure Grid (Q : Rect) where
  I : Type
  finite : Finite I
  cell : I → Rect
  cover : (⋃ i, (cell i).box) = Q.box
  disjoint : Pairwise (Disjoint on fun i => (cell i).inside)

private theorem Grid.box_sub {Q : Rect} (G : Grid Q) (i : G.I) : (G.cell i).box ⊆ Q.box := by
  rw [← G.cover]
  exact subset_iUnion (fun j => (G.cell j).box) i

private theorem Grid.inside_sub {Q : Rect} (G : Grid Q) (i : G.I) : (G.cell i).inside ⊆ Q.inside := by
  rw [← (G.cell i).interior_box, ← Q.interior_box]
  exact interior_mono (G.box_sub i)

private def Grid.halve {Q : Rect} (G : Grid Q) (d : Bool) : Grid Q where
  I := G.I × Bool
  finite := by
    have := G.finite
    infer_instance
  cell ij := (G.cell ij.1).cut d ij.2
  cover := by
    rw [← G.cover]
    ext x
    simp only [mem_iUnion, Prod.exists]
    exact ⟨fun ⟨i,j,h⟩ => ⟨i,(G.cell i).cut_sub d j h⟩, fun ⟨i,hi⟩ => by
      rw [← (G.cell i).union_cut d] at hi
      rcases hi with h | h
      · exact ⟨i,false,h⟩
      · exact ⟨i,true,h⟩⟩
  disjoint := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hn
    by_cases h : i = k
    · subst k
      have hjl : j ≠ l := fun he => hn (Prod.ext rfl he)
      cases j <;> cases l
      · exact (hjl rfl).elim
      · exact (G.cell i).disj_cut d
      · exact ((G.cell i).disj_cut d).symm
      · exact (hjl rfl).elim
    · exact (G.disjoint h).mono ((G.cell i).cut_inside d j) ((G.cell k).cut_inside d l)

private theorem glue {Q : Rect} (G : Grid Q) (e : G.I → Plane ≃ₜ Plane)
    (he : ∀ i x, x ∉ (G.cell i).inside → e i x = x) :
    ∃ g : Plane ≃ₜ Plane,
      (∀ i, EqOn g (e i) (G.cell i).box) ∧
      (∀ x, (∀ i, x ∉ (G.cell i).inside) → g x = x) := by
  classical
  have := G.finite
  let _ : Fintype G.I := Fintype.ofFinite G.I
  have h (S : Finset G.I) : ∃ g : Plane ≃ₜ Plane,
      (∀ i ∈ S, EqOn g (e i) (G.cell i).inside) ∧
      (∀ x, (∀ i ∈ S, x ∉ (G.cell i).inside) → g x = x) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, by simp, fun _ _ => rfl⟩
    | @insert j S hj ih =>
      obtain ⟨g, hg, hfix⟩ := ih
      refine ⟨g.trans (e j), ?_, fun x hx => ?_⟩
      · intro i hi x hx
        change e j (g x) = e i x
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hfix x fun k hk hs =>
            (Set.disjoint_left.mp (G.disjoint (ne_of_mem_of_not_mem hk hj))) hs hx]
        · rw [hg i hi hx]
          apply he
          intro hcontra
          have hm : e i x ∈ (G.cell i).inside := by
            rw [← image_eq_of_fixed_compl (he i)]
            exact mem_image_of_mem _ hx
          exact Set.disjoint_left.mp (G.disjoint (ne_of_mem_of_not_mem hi hj)) hm hcontra
      · change e j (g x) = x
        rw [hfix x (fun i hi => hx i (Finset.mem_insert_of_mem hi)), he j x (hx _ (Finset.mem_insert_self _ _))]
  obtain ⟨g, hg, hfix⟩ := h Finset.univ
  refine ⟨g, fun i => ?_, fun x hx => hfix x (fun i _ => hx i)⟩
  rw [← (G.cell i).closure_inside]
  exact closure_minimal (hg i (Finset.mem_univ _)) (isClosed_eq g.continuous (e i).continuous)


private structure Matching (Q : Rect) (μ ν : Measure Plane) where
  grid : Grid Q
  f : Plane ≃ₜ Plane
  g : Plane ≃ₜ Plane
  f_fixed : ∀ x ∉ Q.inside, f x = x
  g_fixed : ∀ x ∉ Q.inside, g x = x
  mass : ∀ i, μ (f '' (grid.cell i).box) = ν (g '' (grid.cell i).box)
  f_null : ∀ i, μ (f '' ((grid.cell i).box \ (grid.cell i).inside)) = 0
  g_null : ∀ i, ν (g '' ((grid.cell i).box \ (grid.cell i).inside)) = 0

private def Matching.left {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    (i : S.grid.I) : Set Plane := S.f '' (S.grid.cell i).box

private def Matching.right {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    (i : S.grid.I) : Set Plane := S.g '' (S.grid.cell i).box

private def Matching.symm {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) : Matching Q ν μ :=
  ⟨S.grid, S.g, S.f, S.g_fixed, S.f_fixed, fun i => (S.mass i).symm, S.g_null, S.f_null⟩

private def Matching.Refines {Q : Rect} {μ ν : Measure Plane} (S T : Matching Q μ ν) : Prop :=
  ∃ p : T.grid.I → S.grid.I,
    (∀ i z, z ∈ S.left i ↔ ∃ j, p j = i ∧ z ∈ T.left j) ∧
    (∀ i z, z ∈ S.right i ↔ ∃ j, p j = i ∧ z ∈ T.right j)

private theorem Matching.refines_refl {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) :
    S.Refines S := ⟨id, by simp, by simp⟩

private theorem Matching.Refines.trans {Q : Rect} {μ ν : Measure Plane}
    {S T U : Matching Q μ ν} (h : S.Refines T) (h' : T.Refines U) : S.Refines U := by
  obtain ⟨p,hf,hg⟩ := h
  obtain ⟨q,hf',hg'⟩ := h'
  have aux {a : S.grid.I → Set Plane} {b : T.grid.I → Set Plane} {c : U.grid.I → Set Plane}
      (h₁ : ∀ i z, z ∈ a i ↔ ∃ j, p j = i ∧ z ∈ b j)
      (h₂ : ∀ j z, z ∈ b j ↔ ∃ k, q k = j ∧ z ∈ c k) :
      ∀ i z, z ∈ a i ↔ ∃ k, (p ∘ q) k = i ∧ z ∈ c k := by
    intro i z
    constructor
    · intro hz
      obtain ⟨j,hj,hz'⟩ := (h₁ i z).mp hz
      obtain ⟨k,hk,hz''⟩ := (h₂ j z).mp hz'
      exact ⟨k, (congrArg p hk).trans hj, hz''⟩
    · rintro ⟨k,hk,hz⟩
      exact (h₁ i z).mpr ⟨q k, hk, (h₂ (q k) z).mpr ⟨k,rfl,hz⟩⟩
  exact ⟨p ∘ q, aux hf hf', aux hg hg'⟩

private theorem Matching.Refines.symm {Q : Rect} {μ ν : Measure Plane}
    {S T : Matching Q μ ν} (h : S.Refines T) : S.symm.Refines T.symm := by
  obtain ⟨p, hf, hg⟩ := h
  exact ⟨p,hg,hf⟩

private def Matching.Dimensions {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    (w h : ℝ) : Prop :=
  ∀ i, (S.grid.cell i).width ≤ w ∧ (S.grid.cell i).height ≤ h

private theorem adjusted_image {R : Rect} {a e : Plane ≃ₜ Plane} (f : Plane ≃ₜ Plane)
    (h : EqOn a e R.box) {A : Set Plane} (hA : A ⊆ R.box) :
    (a.trans f) '' A = f '' (e '' A) := by
  change (f ∘ a) '' A = _
  rw [image_comp, (h.mono hA).image_eq]

private theorem adjusted_cover {R : Rect} {a e : Plane ≃ₜ Plane} (f : Plane ≃ₜ Plane)
    (h : EqOn a e R.box) (hfix : ∀ x ∉ R.inside, e x = x) (d : Bool) (z : Plane) :
    z ∈ f '' R.box ↔ ∃ i : Bool, z ∈ (a.trans f) '' (R.cut d i).box := by
  have he : (a.trans f) '' (R.cut d false).box ∪ (a.trans f) '' (R.cut d true).box = f '' R.box := by
    rw [← image_union, R.union_cut, adjusted_image f h Subset.rfl, fixed_box hfix]
  rw [← he, mem_union]
  constructor
  · rintro (hh | hh)
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  · rintro ⟨i,hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi

private theorem Matching.halve {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν]
    (S : Matching Q μ ν) (d : Bool) {w h ε : ℝ} (hdim : S.Dimensions w h) (hε : 0 < ε) :
    ∃ T : Matching Q μ ν, S.Refines T ∧
      (∀ x, dist (T.f x) (S.f x) < ε) ∧
      T.Dimensions (if d then w else w/2) (if d then h/2 else h) := by
  classical
  have hu := fixed_uniform S.f.continuous S.f_fixed
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have hs (i : S.grid.I) :
      ∃ e f : Plane ≃ₜ Plane, GoodCut (pull μ S.f) (S.grid.cell i) d e ∧
        GoodCut (pull ν S.g) (S.grid.cell i) d f ∧
        (∀ j, pull μ S.f (e '' ((S.grid.cell i).cut d j).box) =
          pull ν S.g (f '' ((S.grid.cell i).cut d j).box)) ∧ ∀ z, dist (e z) z < δ := by
    let R := S.grid.cell i
    have hbd := R.compact.isClosed.measurableSet.diff R.isOpen.measurableSet
    apply split_pair _ _ R d ?_ ?_ ?_ hδ
    · rw [pull_apply _ _ hbd]; exact S.f_null i
    · rw [pull_apply _ _ hbd]; exact S.g_null i
    · rw [pull_apply _ _ R.compact.isClosed.measurableSet, pull_apply _ _ R.compact.isClosed.measurableSet]
      exact S.mass i
  choose e f he hf hm hdist using hs
  obtain ⟨a,ha,haout⟩ := glue S.grid e (fun i => (he i).1)
  obtain ⟨b,hb,hbout⟩ := glue S.grid f (fun i => (hf i).1)
  have hc : ∀ i z, z ∉ Q.inside → z ∉ (S.grid.cell i).inside := fun i _ hx h' => hx (S.grid.inside_sub i h')
  let T : Matching Q μ ν := {
    grid := S.grid.halve d
    f := a.trans S.f
    g := b.trans S.g
    f_fixed := fun x hx => by
      change S.f (a x) = x
      rw [haout x (fun i => hc i x hx), S.f_fixed x hx]
    g_fixed := fun x hx => by
      change S.g (b x) = x
      rw [hbout x (fun i => hc i x hx), S.g_fixed x hx]
    mass := fun ⟨i,j⟩ => by
      let C := (S.grid.cell i).cut d j
      change μ ((a.trans S.f) '' C.box) = ν ((b.trans S.g) '' C.box)
      have hd := (S.grid.cell i).cut_sub d j
      rw [adjusted_image S.f (ha i) hd, adjusted_image S.g (hb i) hd]
      have h := hm i j
      rw [pull_apply _ _ (C.compact.image (e i).continuous).isClosed.measurableSet,
        pull_apply _ _ (C.compact.image (f i).continuous).isClosed.measurableSet] at h
      exact h
    f_null := fun ⟨i,j⟩ => by
      let C := (S.grid.cell i).cut d j
      change μ ((a.trans S.f) '' (C.box \ C.inside)) = 0
      rw [adjusted_image S.f (ha i) (sdiff_subset.trans ((S.grid.cell i).cut_sub d j))]
      have h := (he i).2 j
      rwa [pull_apply _ _ ((e i).measurableEmbedding.measurableSet_image'
        (C.compact.isClosed.measurableSet.diff C.isOpen.measurableSet))] at h
    g_null := fun ⟨i,j⟩ => by
      let C := (S.grid.cell i).cut d j
      change ν ((b.trans S.g) '' (C.box \ C.inside)) = 0
      rw [adjusted_image S.g (hb i) (sdiff_subset.trans ((S.grid.cell i).cut_sub d j))]
      have h := (hf i).2 j
      rwa [pull_apply _ _ ((f i).measurableEmbedding.measurableSet_image'
        (C.compact.isClosed.measurableSet.diff C.isOpen.measurableSet))] at h
  }
  refine ⟨T, ⟨Prod.fst, ?_, ?_⟩, ?_, ?_⟩
  · intro i z
    change z ∈ S.f '' (S.grid.cell i).box ↔
      ∃ ij : S.grid.I × Bool, ij.1 = i ∧ z ∈ (a.trans S.f) '' ((S.grid.cell ij.1).cut d ij.2).box
    rw [adjusted_cover S.f (ha i) (he i).1 d z]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(i,j),rfl,hj⟩
    · rintro ⟨⟨k,j⟩, rfl,hj⟩
      exact ⟨j,hj⟩
  · intro i z
    change z ∈ S.g '' (S.grid.cell i).box ↔
      ∃ ij : S.grid.I × Bool, ij.1 = i ∧ z ∈ (b.trans S.g) '' ((S.grid.cell ij.1).cut d ij.2).box
    rw [adjusted_cover S.g (hb i) (hf i).1 d z]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(i,j),rfl,hj⟩
    · rintro ⟨⟨k,j⟩, rfl,hj⟩
      exact ⟨j,hj⟩
  · intro x
    apply hu
    change dist (a x) x < δ
    by_cases hx : ∃ i, x ∈ (S.grid.cell i).inside
    · obtain ⟨i,hi⟩ := hx
      rw [ha i ((S.grid.cell i).inside_subset hi)]
      exact hdist i x
    · rw [haout x (not_exists.mp hx), dist_self]
      exact hδ
  · rintro ⟨i,j⟩
    change ((S.grid.cell i).cut d j).width ≤ _ ∧ ((S.grid.cell i).cut d j).height ≤ _
    rw [Rect.cut_width, Rect.cut_height]
    cases d
    · exact ⟨div_le_div_of_nonneg_right (hdim i).1 (by norm_num), (hdim i).2⟩
    · exact ⟨(hdim i).1, div_le_div_of_nonneg_right (hdim i).2 (by norm_num)⟩

private theorem Matching.quarter {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν]
    (S : Matching Q μ ν) {w ε : ℝ} (hdim : S.Dimensions w w) (hε : 0 < ε) :
    ∃ T : Matching Q μ ν, S.Refines T ∧ (∀ x, dist (T.f x) (S.f x) < ε) ∧ T.Dimensions (w/2) (w/2) := by
  obtain ⟨U,hu,hδ,hw⟩ := S.halve false hdim (half_pos hε)
  obtain ⟨T,ht,hδ',hw'⟩ := U.halve true hw (half_pos hε)
  refine ⟨T,hu.trans ht,fun x => lt_of_le_of_lt (dist_triangle _ (U.f x) _) ?_, hw'⟩
  linarith [hδ x,hδ' x]

private theorem Matching.iterate {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν]
    (n : ℕ) (S : Matching Q μ ν) {w ε : ℝ} (hdim : S.Dimensions w w) (hε : 0 < ε) :
    ∃ T : Matching Q μ ν, S.Refines T ∧ (∀ x, dist (T.f x) (S.f x) < ε) ∧
      T.Dimensions (w * (1/2)^n) (w * (1/2)^n) := by
  induction n generalizing S w ε with
  | zero =>
    exact ⟨S,S.refines_refl,fun _ => by rwa [dist_self],by simpa using hdim⟩
  | succ n ih =>
    obtain ⟨U,hu,hδ,hU⟩ := S.quarter hdim (half_pos hε)
    obtain ⟨T,ht,hδ',hT⟩ := ih U hU (half_pos hε)
    have h : w / 2 * (1/2)^n = w * (1/2)^(n+1) := by rw [pow_succ]; ring
    refine ⟨T,hu.trans ht,fun x => lt_of_le_of_lt (dist_triangle _ (U.f x) _) ?_, h ▸ hT⟩
    linarith [hδ x,hδ' x]

private def Matching.MeshLeft {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) (ε : ℝ) : Prop :=
  ∀ i, ∀ x ∈ S.left i, ∀ y ∈ S.left i, dist x y < ε

private theorem Matching.Refines.meshLeft {Q : Rect} {μ ν : Measure Plane}
    {S T : Matching Q μ ν} {ε : ℝ} (h : S.Refines T) (hmesh : S.MeshLeft ε) : T.MeshLeft ε := by
  obtain ⟨p,hp,_⟩ := h
  intro j x hx y hy
  exact hmesh (p j) x ((hp _ _).mpr ⟨j,rfl,hx⟩) y ((hp _ _).mpr ⟨j,rfl,hy⟩)

/-- Refining the coordinate grid while moving the first chart arbitrarily little makes
the subdivisions fine in the first plane. -/
private theorem Matching.smallLeft {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν]
    (S : Matching Q μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Matching Q μ ν, S.Refines T ∧ T.MeshLeft ε := by
  have := S.grid.finite
  obtain ⟨w, hw⟩ := (Set.finite_range (fun i : S.grid.I => (S.grid.cell i).width)).bddAbove
  obtain ⟨h, hh⟩ := (Set.finite_range (fun i : S.grid.I => (S.grid.cell i).height)).bddAbove
  let B := max w h
  have hd : S.Dimensions B B := fun i =>
    ⟨(hw (mem_range_self i)).trans (le_max_left _ _), (hh (mem_range_self i)).trans (le_max_right _ _)⟩
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp (fixed_uniform S.f.continuous S.f_fixed)
    (ε/3) (by positivity)
  have hlim : Tendsto (fun n : ℕ => B * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨T,href,hdist,hT⟩ := S.iterate n hd (show 0 < ε/3 by positivity)
  refine ⟨T,href,?_⟩
  rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have ha := Rect.dist_le hx hy (hT i).1 (hT i).2
  rw [max_self] at ha
  have hb := huc (ha.trans_lt hn)
  have hc := dist_triangle (T.f x) (S.f x) (T.f y)
  have he := dist_triangle (S.f x) (S.f y) (T.f y)
  rw [dist_comm (S.f y) (T.f y)] at he
  linarith [hdist x,hdist y]

private theorem Matching.smallBoth {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (S : Matching Q μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Matching Q μ ν, S.Refines T ∧ T.MeshLeft ε ∧ T.symm.MeshLeft ε := by
  obtain ⟨U,hSU,hU⟩ := S.smallLeft hε
  obtain ⟨V,hUV,hV⟩ := U.symm.smallLeft hε
  exact ⟨V.symm,hSU.trans hUV.symm,hUV.symm.meshLeft hU,hV⟩


private theorem Matching.left_cover {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) :
    (⋃ i, S.left i) = Q.box := by
  simp only [Matching.left, ← image_iUnion, S.grid.cover, fixed_box S.f_fixed]

private theorem Matching.left_closed {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    (i : S.grid.I) : IsClosed (S.left i) :=
  ((S.grid.cell i).compact.image S.f.continuous).isClosed

private theorem Matching.left_disjoint {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) :
    Pairwise (AEDisjoint μ on S.left) := by
  intro i j hij
  change μ (S.left i ∩ S.left j) = 0
  unfold Matching.left
  rw [← image_inter S.f.injective]
  apply measure_mono_null (t := S.f '' ((S.grid.cell i).box \ (S.grid.cell i).inside) ∪
    S.f '' ((S.grid.cell j).box \ (S.grid.cell j).inside)) _ (measure_union_null (S.f_null i) (S.f_null j))
  rintro _ ⟨x, ⟨hi,hj⟩, rfl⟩
  by_cases hx : x ∈ (S.grid.cell i).inside
  · exact Or.inr ⟨x, ⟨hj, Set.disjoint_left.mp (S.grid.disjoint hij) hx⟩, rfl⟩
  · exact Or.inl ⟨x, ⟨hi,hx⟩, rfl⟩

private def Matching.homeo {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν) : Plane ≃ₜ Plane :=
  S.f.symm.trans S.g

private theorem Matching.homeo_fixed {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    {x : Plane} (hx : x ∉ Q.inside) : S.homeo x = x := by
  change S.g (S.f.symm x) = x
  rw [fixed_symm S.f_fixed hx, S.g_fixed x hx]

private theorem Matching.homeo_maps {Q : Rect} {μ ν : Measure Plane} (S : Matching Q μ ν)
    (i : S.grid.I) : MapsTo S.homeo (S.left i) (S.right i) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx, by simp [Matching.homeo]⟩

private theorem Matching.Refines.homeo_maps {Q : Rect} {μ ν : Measure Plane}
    {S T : Matching Q μ ν} (href : S.Refines T) (i : S.grid.I) :
    MapsTo T.homeo (S.left i) (S.right i) := by
  obtain ⟨p,hf,hg⟩ := href
  intro x hx
  obtain ⟨j,hj,hx'⟩ := (hf i x).mp hx
  exact (hg i _).mpr ⟨j,hj,T.homeo_maps j hx'⟩

private theorem build_chain {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (S₀ : Matching Q μ ν) :
    ∃ S : ℕ → Matching Q μ ν,
      (∀ n m, n ≤ m → (S n).Refines (S m)) ∧
      ∀ ε > 0, ∃ n, (S n).MeshLeft ε ∧ (S n).symm.MeshLeft ε := by
  classical
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ex (n : ℕ) (S : Matching Q μ ν) :=
    S.smallBoth (show 0 < δ n by dsimp [δ]; positivity)
  choose next hnext hleft hright using ex
  let S : ℕ → Matching Q μ ν := fun n => Nat.rec S₀ next n
  have href (n : ℕ) : (S n).Refines (S (n+1)) := hnext n (S n)
  refine ⟨S, fun n m hnm => ?_, fun ε hε => ?_⟩
  · induction m, hnm using Nat.le_induction with
    | base => exact (S n).refines_refl
    | succ k _ ih => exact ih.trans (href k)
  · have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hδ.eventually (gt_mem_nhds hε)).exists
    exact ⟨n+1, fun i x hx y hy => (hleft n (S n) i x hx y hy).trans hn,
      fun i x hx y hy => (hright n (S n) i x hx y hy).trans hn⟩

private theorem limit_of_matchings {Q : Rect} {μ ν : Measure Plane}
    (S : ℕ → Matching Q μ ν) (href : ∀ n m, n ≤ m → (S n).Refines (S m))
    (hmesh : ∀ ε > 0, ∃ n, (S n).symm.MeshLeft ε) :
    ∃ f : Plane → Plane, Continuous f ∧ (∀ x ∉ Q.inside, f x = x) ∧
      ∀ n i, MapsTo f ((S n).left i) ((S n).right i) := by
  have hC (x : Plane) : CauchySeq (fun n => (S n).homeo x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := hmesh ε hε
    refine ⟨N,fun m hm k hk => ?_⟩
    by_cases h : x ∈ Q.box
    · obtain ⟨i,hi⟩ : ∃ i, x ∈ (S N).left i := mem_iUnion.mp ((S N).left_cover.symm ▸ h)
      exact hN i _ ((href N m hm).homeo_maps i hi) _ ((href N k hk).homeo_maps i hi)
    · rw [(S m).homeo_fixed (fun h' => h (Q.inside_subset h')),
        (S k).homeo_fixed (fun h' => h (Q.inside_subset h')), dist_self]
      exact hε
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  have hmap (n : ℕ) (i : (S n).grid.I) : MapsTo f ((S n).left i) ((S n).right i) := by
    intro x hx
    apply ((S n).symm.left_closed i).mem_of_tendsto (hf x)
    exact eventually_atTop.mpr ⟨n, fun m hm => (href n m hm).homeo_maps i hx⟩
  have hfix (x : Plane) (hx : x ∉ Q.inside) : f x = x :=
    tendsto_nhds_unique (hf x) (tendsto_const_nhds.congr fun n => ((S n).homeo_fixed hx).symm)
  have hUni : TendstoUniformly (fun n x => (S n).homeo x) f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := hmesh ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    by_cases hx : x ∈ Q.box
    · obtain ⟨i,hi⟩ : ∃ i, x ∈ (S N).left i := mem_iUnion.mp ((S N).left_cover.symm ▸ hx)
      exact hN i _ (hmap N i hi) _ ((href N n hn).homeo_maps i hi)
    · have h : x ∉ Q.inside := fun hh => hx (Q.inside_subset hh)
      rw [hfix x h, (S n).homeo_fixed h, dist_self]
      exact hε
  exact ⟨f, hUni.continuous (Eventually.of_forall fun n => (S n).homeo.continuous).frequently, hfix, hmap⟩

/-- Each limit sends a cell into its partner. Vanishing mesh makes the two limits inverse. -/
private theorem limit_homeo {Q : Rect} {μ ν : Measure Plane}
    (S : ℕ → Matching Q μ ν) (href : ∀ n m, n ≤ m → (S n).Refines (S m))
    (hmesh : ∀ ε > 0, ∃ n, (S n).MeshLeft ε ∧ (S n).symm.MeshLeft ε) :
    ∃ H : Plane ≃ₜ Plane, (∀ x ∉ Q.inside, H x = x) ∧
      ∀ n i, H ⁻¹' (S n).right i = (S n).left i := by
  obtain ⟨f,hf,hfx,hfm⟩ := limit_of_matchings S href (fun ε hε => by
    obtain ⟨n,_,h⟩ := hmesh ε hε
    exact ⟨n,h⟩)
  obtain ⟨g,hg,hgx,hgm⟩ := limit_of_matchings (fun n => (S n).symm)
    (fun n m h => (href n m h).symm) (fun ε hε => by
      obtain ⟨n,h,_⟩ := hmesh ε hε
      exact ⟨n,h⟩)
  have inv {a b : Plane → Plane} {τ ρ : Measure Plane} (T : ℕ → Matching Q τ ρ)
      (hm : ∀ ε > 0, ∃ n, (T n).MeshLeft ε)
      (ha : ∀ n i, MapsTo a ((T n).left i) ((T n).right i))
      (hb : ∀ n i, MapsTo b ((T n).right i) ((T n).left i))
      (hfa : ∀ x ∉ Q.inside, a x = x) (hfb : ∀ x ∉ Q.inside, b x = x) :
      LeftInverse b a := by
    intro x
    by_cases hx : x ∈ Q.box
    · by_contra hn
      obtain ⟨n,hn'⟩ := hm _ (dist_pos.mpr hn)
      obtain ⟨i,hi⟩ : ∃ i, x ∈ (T n).left i := mem_iUnion.mp ((T n).left_cover.symm ▸ hx)
      exact (lt_irrefl _) (hn' i _ (hb n i (ha n i hi)) _ hi)
    · have h : x ∉ Q.inside := fun h => hx (Q.inside_subset h)
      rw [hfa x h, hfb x h]
  have hfg : LeftInverse g f := inv S (fun ε hε => by
    obtain ⟨n,h,_⟩ := hmesh ε hε
    exact ⟨n,h⟩) hfm hgm hfx hgx
  have hgf : LeftInverse f g := inv (fun n => (S n).symm) (fun ε hε => by
    obtain ⟨n,_,h⟩ := hmesh ε hε
    exact ⟨n,h⟩) hgm hfm hgx hfx
  let H : Plane ≃ₜ Plane := ⟨⟨f,g,hfg,hgf⟩, hf, hg⟩
  refine ⟨H,hfx,fun n i => ?_⟩
  ext x
  exact ⟨fun hx => hfg x ▸ hgm n i hx, fun hx => hfm n i hx⟩

/-- Every open set inside the box is exhausted by the cells it contains. -/
private theorem map_eq_of_matchings {Q : Rect} {μ ν : Measure Plane}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (S : ℕ → Matching Q μ ν) (href : ∀ n m, n ≤ m → (S n).Refines (S m))
    (hmesh : ∀ ε > 0, ∃ n, (S n).symm.MeshLeft ε)
    (hOutside : ∀ A : Set Plane, MeasurableSet A → A ⊆ Q.boxᶜ → μ A = ν A)
    (H : Plane ≃ₜ Plane) (hfix : ∀ x ∉ Q.inside, H x = x)
    (hH : ∀ n i, H ⁻¹' (S n).right i = (S n).left i) :
    μ.map H = ν := by
  let M := μ.map H
  have : IsFiniteMeasureOnCompacts M := by
    have hh : pull μ H.symm = M := by rw [pull, Homeomorph.symm_symm]
    rw [← hh]
    infer_instance
  refine Measure.OuterRegular.ext_isOpen (μ := M) fun U hU => ?_
  let A (n : ℕ) : Set Plane := ⋃ i : {i : (S n).grid.I // (S n).right i ⊆ U}, (S n).right i.1
  have hmono : Monotone A := by
    intro n m hnm x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨p,_,hr⟩ := href n m hnm
    obtain ⟨j,hj,hx'⟩ := (hr i.1 x).mp hi
    refine mem_iUnion.mpr ⟨⟨j, fun y hy => i.2 ((hr i.1 y).mpr ⟨j,hj,hy⟩)⟩, hx'⟩
  have hu : (⋃ n, A n) = U ∩ Q.box := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hn
      refine ⟨i.2 hi, ?_⟩
      rw [← (S n).symm.left_cover]
      exact mem_iUnion.mpr ⟨i.1,hi⟩
    · rintro ⟨hx,hxQ⟩
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨n,hn⟩ := hmesh ε hε
      obtain ⟨i,hi⟩ : ∃ i, x ∈ (S n).right i := mem_iUnion.mp ((S n).symm.left_cover.symm ▸ hxQ)
      refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨i,?_⟩,hi⟩⟩
      intro y hy
      exact hball (hn i y hy x hi)
  have eq_mass (n : ℕ) : M (A n) = ν (A n) := by
    classical
    have := (S n).grid.finite
    have hMeas (i : (S n).grid.I) : MeasurableSet ((S n).right i) := ((S n).symm.left_closed i).measurableSet
    have hM : Pairwise (AEDisjoint M on (S n).right) := by
      intro i j hij
      change μ.map H ((S n).right i ∩ (S n).right j) = 0
      rw [Measure.map_apply H.continuous.measurable ((hMeas i).inter (hMeas j)), preimage_inter, hH, hH]
      exact (S n).left_disjoint hij
    have hν : Pairwise (AEDisjoint ν on (S n).right) := (S n).symm.left_disjoint
    let J := {i : (S n).grid.I // (S n).right i ⊆ U}
    change M (⋃ i : J, (S n).right i.1) = ν (⋃ i : J, (S n).right i.1)
    let C : J → Set Plane := fun i => (S n).right i.1
    change M (⋃ i, C i) = ν (⋃ i, C i)
    have hMd : Pairwise (AEDisjoint M on C) := fun i j hij => hM (Subtype.val_injective.ne hij)
    have hνd : Pairwise (AEDisjoint ν on C) := fun i j hij => hν (Subtype.val_injective.ne hij)
    have hC (i : J) : MeasurableSet (C i) := hMeas i.1
    rw [measure_iUnion₀ hMd (fun i => (hC i).nullMeasurableSet),
      measure_iUnion₀ hνd (fun i => (hC i).nullMeasurableSet)]
    apply tsum_congr
    intro i
    change μ.map H ((S n).right i.1) = ν ((S n).right i.1)
    rw [Measure.map_apply H.continuous.measurable (hMeas i.1), hH]
    exact (S n).mass i.1
  have hI : M (U ∩ Q.box) = ν (U ∩ Q.box) := by
    rw [← hu, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr eq_mass
  have hC : M (U \ Q.box) = ν (U \ Q.box) := by
    change μ.map H (U \ Q.box) = _
    rw [Measure.map_apply H.continuous.measurable (hU.measurableSet.diff Q.compact.isClosed.measurableSet)]
    have he : H ⁻¹' (U \ Q.box) = U \ Q.box := by
      ext x
      constructor
      · intro hx
        change H x ∈ U \ Q.box at hx
        have h : H x ∉ Q.inside := fun hz => hx.2 (Q.inside_subset hz)
        have hw : H.symm (H x) = H x := fixed_symm hfix h
        rw [H.symm_apply_apply] at hw
        rwa [← hw] at hx
      · intro hx
        change H x ∈ U \ Q.box
        rw [hfix x (fun h => hx.2 (Q.inside_subset h))]
        exact hx
    rw [he]
    exact hOutside _ (hU.measurableSet.diff Q.compact.isClosed.measurableSet) (fun _ hz => hz.2)
  rw [← measure_inter_add_sdiff U Q.compact.isClosed.measurableSet,
    hI,hC,measure_inter_add_sdiff U Q.compact.isClosed.measurableSet]

/-- Successive mass-matched subdivisions are made fine on each side in turn. -/
private theorem planar_transport (Q : Rect) (μ ν : Measure Plane)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : μ (Q.box \ Q.inside) = 0) (hν : ν (Q.box \ Q.inside) = 0)
    (hm : μ Q.box = ν Q.box)
    (hOutside : ∀ A : Set Plane, MeasurableSet A → A ⊆ Q.boxᶜ → μ A = ν A) :
    ∃ H : Plane ≃ₜ Plane, (∀ x ∉ Q.inside, H x = x) ∧ μ.map H = ν := by
  let G : Grid Q := ⟨Unit, inferInstance, fun _ => Q, iUnion_const Q.box, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  let S₀ : Matching Q μ ν := ⟨G,Homeomorph.refl _,Homeomorph.refl _,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => by simpa [G] using hm,fun _ => by simpa [G] using hμ,
    fun _ => by simpa [G] using hν⟩
  obtain ⟨S,href,hmesh⟩ := build_chain S₀
  obtain ⟨H,hfix,hH⟩ := limit_homeo S href hmesh
  refine ⟨H,hfix,map_eq_of_matchings S href (fun ε hε => ?_) hOutside H hfix hH⟩
  obtain ⟨n,_,hn⟩ := hmesh ε hε
  exact ⟨n,hn⟩


private theorem rectangle_boundary_null (Q : Rect) :
    (volume : Measure (Space 2)) ((Homeomorph.finTwoArrow : Space 2 ≃ₜ Plane) ⁻¹' (Q.box \ Q.inside)) = 0 := by
  let e : Space 2 ≃ₜ Plane := Homeomorph.finTwoArrow
  have hn (i : Fin 2) (z : ℝ) : volume ((fun x : Space 2 => x i) ⁻¹' {z}) = 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) i).preimage_null
      (measure_singleton _)
  let A (i : Fin 2) (z : ℝ) : Set (Space 2) := (fun x : Space 2 => x i) ⁻¹' {z}
  refine measure_mono_null (t := (A 0 Q.l ∪ A 0 Q.r) ∪ (A 1 Q.b ∪ A 1 Q.t)) ?_
    (measure_union_null (measure_union_null (hn 0 _) (hn 0 _)) (measure_union_null (hn 1 _) (hn 1 _)))
  intro x hx
  change e x ∈ Q.box \ Q.inside at hx
  have h₀ : Q.l ≤ x 0 ∧ x 0 ≤ Q.r := hx.1.1
  have h₁ : Q.b ≤ x 1 ∧ x 1 ≤ Q.t := hx.1.2
  have h : x 0 = Q.l ∨ x 0 = Q.r ∨ x 1 = Q.b ∨ x 1 = Q.t := by
    by_contra! h
    exact hx.2 ⟨⟨lt_of_le_of_ne h₀.1 h.1.symm, lt_of_le_of_ne h₀.2 h.2.1⟩,
      ⟨lt_of_le_of_ne h₁.1 h.2.2.1.symm, lt_of_le_of_ne h₁.2 h.2.2.2⟩⟩
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl (mem_singleton_iff.mpr h))
  · exact Or.inl (Or.inr (mem_singleton_iff.mpr h))
  · exact Or.inr (Or.inl (mem_singleton_iff.mpr h))
  · exact Or.inr (Or.inr (mem_singleton_iff.mpr h))

private theorem straighten : OMA.R_mo_457124_R1.H1 := by
  intro g hcont hsurj hsupport hnull
  obtain ⟨K,hK,hg⟩ := hsupport
  let eU := UniformEquiv.finTwoArrow ℝ
  let e : Space 2 ≃ₜ Plane := Homeomorph.finTwoArrow
  let G : Space 2 → Plane := e ∘ g
  let ν : Measure Plane := (volume : Measure (Space 2)).map e
  let μ : Measure Plane := (volume : Measure (Space 2)).map G
  have hG : Continuous G := e.continuous.comp hcont
  have hc : IsCompact ((e '' K) ∪ (G '' K)) :=
    (hK.image e.continuous).union (hK.image hG)
  obtain ⟨r, hr₀, hr⟩ := hc.isBounded.subset_ball_lt 0 (0 : Plane)
  let Q : Rect := ⟨-r,r,-r,r,by linarith,by linarith⟩
  have hQ : (e '' K) ∪ (G '' K) ⊆ Q.inside := by
    intro z hz
    have h := hr hz
    simp only [Metric.mem_ball, Prod.dist_eq, show (0:Plane).1 = 0 from rfl,
      show (0:Plane).2 = 0 from rfl, Real.dist_eq, sub_zero, max_lt_iff] at h
    exact ⟨abs_lt.mp h.1,abs_lt.mp h.2⟩
  have hecomp (U : Set Plane) : e.symm '' U = e ⁻¹' U := by
    exact e.symm.toEquiv.image_eq_preimage_symm U
  have h_fin_ν : IsFiniteMeasureOnCompacts ν := ⟨fun U hU => by
    change (volume : Measure (Space 2)).map ⇑e U < ∞
    rw [Measure.map_apply e.continuous.measurable hU.isClosed.measurableSet, ← hecomp]
    exact (hU.image e.symm.continuous).measure_lt_top⟩
  have h_fin_μ : IsFiniteMeasureOnCompacts μ := ⟨fun U hU => by
    change (volume : Measure (Space 2)).map G U < ∞
    rw [Measure.map_apply hG.measurable hU.isClosed.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (hK.union (hU.image e.symm.continuous)).measure_lt_top
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl h
    · apply Or.inr
      rw [hecomp]
      change e x ∈ U
      change e (g x) ∈ U at hx
      rwa [hg x h] at hx⟩
  have h_pos_ν : Measure.IsOpenPosMeasure ν := e.continuous.isOpenPosMeasure_map e.surjective
  have h_pos_μ : Measure.IsOpenPosMeasure μ := hG.isOpenPosMeasure_map (e.surjective.comp hsurj)
  have hept (z : Plane) : e ⁻¹' ({z} : Set Plane) = {e.symm z} := by
    ext x
    change e x = z ↔ x = e.symm z
    exact e.eq_symm_apply.symm
  have h_null_ν : NullSingletonClass ν := ⟨fun z => by
    change (volume : Measure (Space 2)).map ⇑e {z} = 0
    rw [Measure.map_apply e.continuous.measurable (measurableSet_singleton z), hept, measure_singleton]⟩
  have h_null_μ : NullSingletonClass μ := ⟨fun z => by
    change (volume : Measure (Space 2)).map G {z} = 0
    rw [Measure.map_apply hG.measurable (measurableSet_singleton z)]
    change volume ((e ∘ g) ⁻¹' {z}) = 0
    rw [preimage_comp, hept]
    exact hnull _⟩
  have hout (A : Set Plane) (hA : A ⊆ Q.insideᶜ) : G ⁻¹' A = e ⁻¹' A := by
    ext x
    constructor
    · intro hx
      have hh : x ∉ K := fun h => hA hx (hQ (Or.inr (mem_image_of_mem G h)))
      change e (g x) ∈ A at hx
      rwa [hg x hh] at hx
    · intro hx
      have hh : x ∉ K := fun h => hA hx (hQ (Or.inl (mem_image_of_mem e h)))
      change e (g x) ∈ A
      rwa [hg x hh]
  have hExterior (A : Set Plane) (hm : MeasurableSet A) (hA : A ⊆ Q.insideᶜ) : μ A = ν A := by
    change (volume : Measure (Space 2)).map G A = (volume : Measure (Space 2)).map ⇑e A
    rw [Measure.map_apply hG.measurable hm, Measure.map_apply e.continuous.measurable hm, hout A hA]
  have hBox : μ Q.box = ν Q.box := by
    have he : G ⁻¹' Q.box = e ⁻¹' Q.box := by
      have h := hout Q.boxᶜ (compl_subset_compl.mpr Q.inside_subset)
      simpa only [preimage_compl, compl_inj_iff] using h
    change (volume : Measure (Space 2)).map G Q.box = (volume : Measure (Space 2)).map ⇑e Q.box
    rw [Measure.map_apply hG.measurable Q.compact.isClosed.measurableSet,
      Measure.map_apply e.continuous.measurable Q.compact.isClosed.measurableSet, he]
  have hbdν : ν (Q.box \ Q.inside) = 0 := by
    change (volume : Measure (Space 2)).map ⇑e (Q.box \ Q.inside) = 0
    rw [Measure.map_apply e.continuous.measurable (Q.compact.isClosed.measurableSet.diff Q.isOpen.measurableSet)]
    exact rectangle_boundary_null Q
  have hbdμ : μ (Q.box \ Q.inside) = 0 :=
    (hExterior _ (Q.compact.isClosed.measurableSet.diff Q.isOpen.measurableSet) (fun _ hx => hx.2)).trans hbdν
  obtain ⟨H,hfix,hmap⟩ := planar_transport Q μ ν hbdμ hbdν hBox
    (fun A hA hsub => hExterior A hA (hsub.trans (compl_subset_compl.mpr Q.inside_subset)))
  let H' := (e.trans H).trans e.symm
  refine ⟨H', ?_, ⟨e.symm '' Q.box, Q.compact.image e.symm.continuous, ?_⟩,
    ⟨H'.continuous.measurable.comp hcont.measurable, ?_⟩⟩
  · exact (eU.symm.uniformContinuous.comp (fixed_uniform H.continuous hfix)).comp eU.uniformContinuous
  · intro x hx
    change e.symm (H (e x)) = x
    have he : e x ∉ Q.inside := fun hh => hx (by
      rw [hecomp]
      exact Q.inside_subset hh)
    rw [hfix (e x) he, e.symm_apply_apply]
  · have hm : (volume : Measure (Space 2)).map (H' ∘ g) = (μ.map H).map e.symm := by
      rw [Measure.map_map e.symm.continuous.measurable H.continuous.measurable]
      exact (Measure.map_map (e.symm.continuous.comp H.continuous).measurable hG.measurable).symm
    rw [hm, hmap]
    exact (Measure.map_map e.symm.continuous.measurable e.continuous.measurable).trans
      (by rw [show (e.symm : Plane → Space 2) ∘ e = id from funext e.symm_apply_apply, Measure.map_id])


end

end OMA.PlanarTransport

theorem OMA.solution : OMA.R_mo_457124_R1.H1 := by
  exact OMA.PlanarTransport.straighten
