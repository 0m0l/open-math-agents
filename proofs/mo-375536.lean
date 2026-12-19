import OMAStatements.S_mo_375536

open Set Metric Filter Function
open scoped Topology Pointwise

namespace OMA.P_mo_375536

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def lower (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) : Set Plane :=
  K ∩ f ⁻¹' Iic t

private def upper (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) : Set Plane :=
  K ∩ f ⁻¹' Ici t

private lemma upper_eq_lower_neg (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    upper K f t = lower K (-f) (-t) := by
  ext x
  simp [upper, lower]

private lemma lower_subset (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    lower K f t ⊆ K := inter_subset_left

private lemma upper_subset (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    upper K f t ⊆ K := inter_subset_left

private lemma lower_mono {K L : Set Plane} (h : K ⊆ L) (f : Plane →L[ℝ] ℝ)
    {s t : ℝ} (hst : s ≤ t) : lower K f s ⊆ lower L f t :=
  fun _ hx => ⟨h hx.1, hx.2.trans hst⟩

private lemma upper_mono {K L : Set Plane} (h : K ⊆ L) (f : Plane →L[ℝ] ℝ)
    {s t : ℝ} (hst : s ≤ t) : upper K f t ⊆ upper L f s :=
  fun _ hx => ⟨h hx.1, hst.trans hx.2⟩

private lemma lower_convex {K : Set Plane} (hK : Convex ℝ K) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    Convex ℝ (lower K f t) :=
  hK.inter (convex_halfSpace_le f.toLinearMap.isLinear t)

private lemma upper_convex {K : Set Plane} (hK : Convex ℝ K) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    Convex ℝ (upper K f t) :=
  hK.inter (convex_halfSpace_ge f.toLinearMap.isLinear t)

private lemma lower_closed {K : Set Plane} (hK : IsClosed K) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    IsClosed (lower K f t) :=
  hK.inter (isClosed_Iic.preimage f.continuous)

private lemma lower_union_upper (K : Set Plane) (f : Plane →L[ℝ] ℝ) (t : ℝ) :
    lower K f t ∪ upper K f t = K := by
  ext x
  simp only [mem_union, lower, upper, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici,
    ← and_or_left, le_total, and_true]

private abbrev Units := {u : Plane // ‖u‖ = 1}

private instance : Nonempty Units :=
  ⟨⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp [EuclideanSpace.single]⟩⟩

private noncomputable abbrev project (u : Plane) : Plane →L[ℝ] ℝ := innerSL ℝ u

private lemma unit_lipschitz (u : Units) : LipschitzWith 1 (project u.1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa only [innerSL_apply_apply, u.property, one_mul] using
    (norm_inner_le_norm u.1 (x - y))

private noncomputable def width (K : Set Plane) : ℝ :=
  ⨅ u : Units, diam (project u.1 '' K)

private lemma width_eq {K : Set Plane} (hK : Bornology.IsBounded K) :
    width K = OMA.S_mo_375536.leastWidth K := by
  unfold width OMA.S_mo_375536.leastWidth iInf
  congr 1
  ext r
  simp only [mem_range, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, (Real.diam_eq ((unit_lipschitz u).isBounded_image hK)).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, Real.diam_eq ((unit_lipschitz ⟨u, hu⟩).isBounded_image hK)⟩

private lemma width_nonneg (K : Set Plane) : 0 ≤ width K :=
  le_ciInf fun _ => diam_nonneg

private lemma width_le_dir (K : Set Plane) (u : Units) :
    width K ≤ diam (project u.1 '' K) :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact diam_nonneg⟩ u

private lemma width_le_diam {K : Set Plane} (hK : Bornology.IsBounded K) :
    width K ≤ diam K := by
  obtain ⟨u⟩ := (inferInstance : Nonempty Units)
  exact (width_le_dir K u).trans (by simpa using (unit_lipschitz u).diam_image_le K hK)

private lemma width_mono {K L : Set Plane} (h : K ⊆ L) (hL : Bornology.IsBounded L) :
    width K ≤ width L := by
  apply ciInf_mono
  · exact ⟨0, by rintro _ ⟨u, rfl⟩; exact diam_nonneg⟩
  · intro u
    exact diam_mono (image_mono h) ((unit_lipschitz u).isBounded_image hL)

private lemma width_closure (K : Set Plane) : width (closure K) = width K := by
  unfold width
  congr 1
  funext u
  rw [← diam_closure (project u.1 '' closure K), closure_image_closure (project u.1).continuous,
    diam_closure]

private def affineScale (p : Plane) (r : ℝ) (x : Plane) : Plane := p + r • x

private lemma diam_affineScale {K : Set Plane} (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    diam (affineScale p r '' K) = r * diam K := by
  rw [show affineScale p r '' K = (p + ·) '' (r • K) by
      change affineScale p r '' K = (p + ·) '' ((r • ·) '' K)
      rw [image_image]
      rfl,
    (isometry_add_left p).diam_image, diam_smul₀, Real.norm_of_nonneg hr]

private lemma width_affineScale {K : Set Plane} (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    width (affineScale p r '' K) = r * width K := by
  unfold width
  rw [← smul_eq_mul, Real.smul_iInf_of_nonneg hr]
  congr 1
  funext u
  have he : project u.1 '' (affineScale p r '' K) =
      (project u.1 p + ·) '' (r • (project u.1 '' K)) := by
    change project u.1 '' (affineScale p r '' K) =
      (project u.1 p + ·) '' ((r • ·) '' (project u.1 '' K))
    simp only [image_image, affineScale, map_add, map_smul]
  rw [he, (isometry_add_left _).diam_image, diam_smul₀, Real.norm_of_nonneg hr, smul_eq_mul]

private lemma width_pos {K : Set Plane} (hK : Bornology.IsBounded K)
    (hi : (interior K).Nonempty) : 0 < width K := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply lt_of_lt_of_le (half_pos hr)
  apply le_ciInf
  intro u
  have hy : x + (r / 2) • (u : Plane) ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, u.property, mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
    linarith)
  have h := dist_le_diam_of_mem ((unit_lipschitz u).isBounded_image hK)
    (mem_image_of_mem (project u.1) (interior_subset hx))
    (mem_image_of_mem (project u.1) hy)
  rw [dist_comm, dist_eq_norm, map_add, map_smul, add_sub_cancel_left, norm_smul] at h
  simpa [real_inner_self_eq_norm_sq, u.property, Real.norm_of_nonneg (half_pos hr).le] using h

private structure Size (F : Set Plane → ℝ) : Prop where
  nonneg : ∀ K, 0 ≤ F K
  mono : ∀ {K L}, K ⊆ L → Bornology.IsBounded L → F K ≤ F L
  le_diam : ∀ {K}, Bornology.IsBounded K → F K ≤ diam K
  scale : ∀ {K}, Bornology.IsBounded K → ∀ p : Plane, ∀ {r : ℝ}, 0 < r →
    F (affineScale p r '' K) = r * F K
  closure : ∀ K, F (closure K) = F K
  pos : ∀ {K}, Bornology.IsBounded K → (interior K).Nonempty → 0 < F K

private lemma width_size : Size width :=
  ⟨width_nonneg, width_mono, width_le_diam, fun _ p _ hr => width_affineScale p hr.le,
    width_closure, width_pos⟩

private lemma diam_size : Size (diam : Set Plane → ℝ) :=
  ⟨fun _ => diam_nonneg, diam_mono, fun _ => le_rfl, fun _ p _ hr => diam_affineScale p hr.le,
    diam_closure, fun hb hi => (width_pos hb hi).trans_le (width_le_diam hb)⟩

private noncomputable def direction (s : ℝ) : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + s • EuclideanSpace.proj 1

private lemma direction_apply (s : ℝ) (x : Plane) :
    direction s x = x 0 + s * x 1 := rfl

private lemma eq_of_coords {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

private lemma direction_injective_pair {s t : ℝ} (hst : s ≠ t) {x y : Plane}
    (hs : direction s x = direction s y) (ht : direction t x = direction t y) : x = y := by
  rw [direction_apply, direction_apply] at hs ht
  have h1 : x 1 = y 1 := by
    have hmul : (s - t) * (x 1 - y 1) = 0 := by nlinarith only [hs, ht]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hst))
  have h0 : x 0 = y 0 := by rw [h1] at hs; linarith
  exact eq_of_coords h0 h1

private lemma lower_scale (K : Set Plane) (f : Plane →L[ℝ] ℝ) (p : Plane)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    lower (affineScale p r '' K) f (f p + r * t) = affineScale p r '' lower K f t := by
  have hf (x : Plane) : f (affineScale p r x) = f p + r * f x := by simp [affineScale]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
    change f (affineScale p r x) ≤ f p + r * t at hxt
    rw [hf, add_le_add_iff_left, mul_le_mul_iff_right₀ hr] at hxt
    exact ⟨x, ⟨hx, hxt⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change f (affineScale p r x) ≤ f p + r * t
    rw [hf, add_le_add_iff_left, mul_le_mul_iff_right₀ hr]
    exact hxt

private lemma upper_scale (K : Set Plane) (f : Plane →L[ℝ] ℝ) (p : Plane)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    upper (affineScale p r '' K) f (f p + r * t) = affineScale p r '' upper K f t := by
  rw [upper_eq_lower_neg, upper_eq_lower_neg]
  convert lower_scale K (-f) p hr (-t) using 2
  simp [mul_neg, add_comm]

/-- The infimum of the largest piece size for successive cuts in prescribed directions,
where each new cut acts on the upper part of the previous cut. -/
private noncomputable def cost (F : Set Plane → ℝ) : List ℝ → Set Plane → ℝ
  | [], K => F K
  | s :: rest, K => ⨅ t : ℝ, max (F (lower K (direction s) t)) (cost F rest (upper K (direction s) t))

private lemma cost_nonneg {F : Set Plane → ℝ} (hF : Size F)
    (l : List ℝ) (K : Set Plane) : 0 ≤ cost F l K := by
  cases l with
  | nil => exact hF.nonneg K
  | cons s rest =>
    rw [cost]
    exact le_ciInf fun t => (hF.nonneg (lower K (direction s) t)).trans (le_max_left _ _)

private lemma cost_bddBelow {F : Set Plane → ℝ} (hF : Size F)
    (l : List ℝ) (K : Set Plane) (f : Plane →L[ℝ] ℝ) :
    BddBelow (range fun t : ℝ => max (F (lower K f t)) (cost F l (upper K f t))) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (hF.nonneg (lower K f t)).trans (le_max_left _ _)⟩

private lemma cost_le_size {F : Set Plane → ℝ} (hF : Size F)
    (l : List ℝ) {K : Set Plane} (hK : Bornology.IsBounded K) : cost F l K ≤ F K := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons s rest ih =>
    rw [cost]
    refine ciInf_le_of_le (cost_bddBelow hF rest K (direction s)) 0 ?_
    exact max_le (hF.mono (lower_subset K _ _) hK)
      ((ih (hK.subset (upper_subset K _ _))).trans (hF.mono (upper_subset K _ _) hK))

private lemma cost_mono {F : Set Plane → ℝ} (hF : Size F)
    (l : List ℝ) {K L : Set Plane} (h : K ⊆ L) (hL : Bornology.IsBounded L) :
    cost F l K ≤ cost F l L := by
  induction l generalizing K L with
  | nil => exact hF.mono h hL
  | cons s rest ih =>
    rw [cost, cost]
    refine ciInf_mono (cost_bddBelow hF rest K (direction s)) fun t => ?_
    exact max_le_max
      (hF.mono (lower_mono h _ le_rfl) (hL.subset (lower_subset L _ _)))
      (ih (upper_mono h _ le_rfl) (hL.subset (upper_subset L _ _)))

private lemma cost_scale {F : Set Plane → ℝ} (hF : Size F) (l : List ℝ)
    {K : Set Plane} (hK : Bornology.IsBounded K) (p : Plane) {r : ℝ} (hr : 0 < r) :
    cost F l (affineScale p r '' K) = r * cost F l K := by
  induction l generalizing K with
  | nil => exact hF.scale hK p hr
  | cons s rest ih =>
    let f := direction s
    let L := affineScale p r '' K
    let G := fun t : ℝ => max (F (lower L f t)) (cost F rest (upper L f t))
    have hsurj : Surjective (fun t : ℝ => f p + r * t) := by
      intro t
      refine ⟨(t - f p) / r, ?_⟩
      field_simp
      ring
    change (⨅ t, G t) = r * ⨅ t : ℝ, max (F (lower K f t)) (cost F rest (upper K f t))
    rw [← hsurj.iInf_comp G, ← smul_eq_mul, Real.smul_iInf_of_nonneg hr.le]
    congr 1
    funext t
    change max (F (lower L f (f p + r * t))) (cost F rest (upper L f (f p + r * t))) = _
    rw [lower_scale K f p hr, upper_scale K f p hr, hF.scale (hK.subset (lower_subset K f t)) p hr,
      ih (hK.subset (upper_subset K f t)), smul_eq_mul, mul_max_of_nonneg _ _ hr.le]

private lemma direction_surjective (s : ℝ) : Surjective (direction s) := by
  intro t
  refine ⟨EuclideanSpace.single (0 : Fin 2) t, ?_⟩
  simp [direction_apply, EuclideanSpace.single]

private lemma interior_lower {K : Set Plane} {f : Plane →L[ℝ] ℝ} (hf : Surjective f) (t : ℝ) :
    interior (lower K f t) = interior K ∩ f ⁻¹' Iio t := by
  rw [lower, interior_inter, f.interior_preimage hf, interior_Iic]

private lemma interior_upper {K : Set Plane} {f : Plane →L[ℝ] ℝ} (hf : Surjective f) (t : ℝ) :
    interior (upper K f t) = interior K ∩ f ⁻¹' Ioi t := by
  rw [upper, interior_inter, f.interior_preimage hf, interior_Ici]

private lemma interiors_cut_nonempty {K : Set Plane} (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) {f : Plane →L[ℝ] ℝ} (hf : Surjective f)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) {t : ℝ} (hpt : f p < t) (htq : t < f q) :
    (interior (lower K f t)).Nonempty ∧ (interior (upper K f t)).Nonempty := by
  have hcl : K ⊆ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  rw [interior_lower hf, interior_upper hf, inter_comm (interior K), inter_comm (interior K)]
  exact ⟨mem_closure_iff_nhds.mp (hcl hp) _ ((isOpen_Iio.preimage f.continuous).mem_nhds hpt),
    mem_closure_iff_nhds.mp (hcl hq) _ ((isOpen_Ioi.preimage f.continuous).mem_nhds htq)⟩

/-- Shrinking a larger cap about its extreme point controls the change of the infimum. -/
private lemma cap_cost_diff {F : Set Plane → ℝ} (hF : Size F) (l : List ℝ)
    {K : Set Plane} (hK : Convex ℝ K) (hb : Bornology.IsBounded K)
    (f : Plane →L[ℝ] ℝ) {p : Plane} (hp : p ∈ K)
    {d a b : ℝ} (hd : f p < d) (ha : d ≤ a) (hab : a ≤ b) :
    cost F l (lower K f b) - cost F l (lower K f a) ≤ (diam K / (d - f p)) * (b - a) := by
  let r := (a - f p) / (b - f p)
  have hpb : 0 < b - f p := sub_pos.mpr ((hd.trans_le ha).trans_le hab)
  have hr : 0 < r := div_pos (sub_pos.mpr (hd.trans_le ha)) hpb
  have hr1 : r ≤ 1 := (div_le_one hpb).mpr (sub_le_sub_right hab _)
  have hre : r * (b - f p) = a - f p := div_mul_cancel₀ _ hpb.ne'
  have hsub : affineScale ((1 - r) • p) r '' lower K f b ⊆ lower K f a := by
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    refine ⟨hK hp hx (sub_nonneg.mpr hr1) hr.le (sub_add_cancel _ _), ?_⟩
    change f ((1 - r) • p + r • x) ≤ a
    simp only [map_add, map_smul, smul_eq_mul]
    have hxb' : f x ≤ b := hxb
    linarith only [mul_le_mul_of_nonneg_left hxb' hr.le, hre]
  have hbound := cost_mono hF l hsub (hb.subset (lower_subset K f a))
  rw [cost_scale hF l (hb.subset (lower_subset K f b)) _ hr] at hbound
  have hratio : 1 - r = (b - a) / (b - f p) := by
    dsimp [r]
    field_simp
    ring
  have hsize : cost F l (lower K f b) ≤ diam K :=
    (cost_le_size hF l (hb.subset (lower_subset K f b))).trans
      ((hF.mono (lower_subset K f b) hb).trans (hF.le_diam hb))
  calc
    _ ≤ (1 - r) * cost F l (lower K f b) := by linarith only [hbound]
    _ = ((b - a) / (b - f p)) * cost F l (lower K f b) := by rw [hratio]
    _ ≤ ((b - a) / (d - f p)) * diam K :=
      mul_le_mul (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (sub_pos.mpr hd)
        (sub_le_sub_right (ha.trans hab) _)) hsize (cost_nonneg hF l _) (by positivity)
    _ = _ := by ring

private lemma continuousAt_lower_cost {F : Set Plane → ℝ} (hF : Size F) (l : List ℝ)
    {K : Set Plane} (hK : Convex ℝ K) (hb : Bornology.IsBounded K)
    (f : Plane →L[ℝ] ℝ) {p : Plane} (hp : p ∈ K) {t : ℝ} (hpt : f p < t) :
    ContinuousAt (fun u => cost F l (lower K f u)) t := by
  let d := (f p + t) / 2
  have hd : f p < d := by dsimp [d]; linarith
  have hdt : d < t := by dsimp [d]; linarith
  let M : NNReal := ⟨diam K / (d - f p), div_nonneg diam_nonneg (sub_nonneg.mpr hd.le)⟩
  let G := fun u => cost F l (lower K f u)
  have hlip : LipschitzOnWith M G (Ici d) := by
    have help (a b : ℝ) (ha : d ≤ a) (hab : a ≤ b) : dist (G a) (G b) ≤ M * dist a b := by
      have hm : G a ≤ G b :=
        cost_mono hF l (lower_mono (Subset.rfl) f hab) (hb.subset (lower_subset K f b))
      rw [dist_comm (G a), dist_comm a, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact cap_cost_diff hF l hK hb f hp hd ha hab
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb'
    rcases le_total a b with h | h
    · exact help a b ha h
    · simpa only [dist_comm] using (help b a hb' h)
  exact (hlip.continuousOn t hdt.le).continuousAt (Ici_mem_nhds hdt)

private lemma continuousAt_upper_cost {F : Set Plane → ℝ} (hF : Size F) (l : List ℝ)
    {K : Set Plane} (hK : Convex ℝ K) (hb : Bornology.IsBounded K)
    (f : Plane →L[ℝ] ℝ) {p : Plane} (hp : p ∈ K) {t : ℝ} (htp : t < f p) :
    ContinuousAt (fun u => cost F l (upper K f u)) t := by
  simp_rw [upper_eq_lower_neg]
  exact (continuousAt_lower_cost hF l hK hb (-f) hp (by simpa using htp)).comp
    continuous_neg.continuousAt

private def UniqueMax (K : Set Plane) (f : Plane → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, (∀ z ∈ K, f z ≤ f x) → (∀ z ∈ K, f z ≤ f y) → x = y

private def GoodDirection (K : Set Plane) (s : ℝ) : Prop :=
  UniqueMax K (direction s) ∧ UniqueMax K (-direction s : Plane →L[ℝ] ℝ)

private lemma small_cap {K : Set Plane} (hK : IsCompact K) (f : Plane →L[ℝ] ℝ)
    {p : Plane} (hp : p ∈ K) (hmin : ∀ x ∈ K, f p ≤ f x)
    (hunique : UniqueMax K (-f : Plane →L[ℝ] ℝ)) {b ε : ℝ} (hb : f p < b) (hε : 0 < ε) :
    ∃ t ∈ Ioo (f p) b, diam (lower K f t) < ε := by
  let T := K \ ball p (ε / 4)
  have hgap : ∃ c > f p, ∀ x ∈ K, f x < c → x ∈ ball p (ε / 4) := by
    by_cases hT : T.Nonempty
    · have hTc : IsCompact T := hK.diff isOpen_ball
      obtain ⟨q, hq, hqmin⟩ := hTc.exists_isMinOn hT f.continuous.continuousOn
      have hlt : f p < f q := by
        refine lt_of_le_of_ne (hmin q hq.1) ?_
        intro he
        have hh : (∀ z ∈ K, (-f : Plane →L[ℝ] ℝ) z ≤ (-f : Plane →L[ℝ] ℝ) p) := by
          intro z hz
          simpa only [neg_apply, neg_le_neg_iff] using hmin z hz
        have hpq : p = q := hunique p hp q hq.1 hh (by simpa only [neg_apply, ← he] using hh)
        exact hq.2 (by simpa [← hpq] using (show 0 < ε / 4 by positivity))
      refine ⟨f q, hlt, fun x hx hxc => ?_⟩
      by_contra hn
      exact (not_le_of_gt hxc) (hqmin (show x ∈ T from ⟨hx, hn⟩))
    · refine ⟨f p + 1, by linarith, fun x hx _ => ?_⟩
      by_contra hn
      exact hT ⟨x, hx, hn⟩
  obtain ⟨c, hc, hball⟩ := hgap
  let t := (f p + min c b) / 2
  have ht : f p < t ∧ t < min c b := by
    have hm := lt_min hc hb
    dsimp [t]
    constructor <;> linarith
  refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, ?_⟩
  have hsub : lower K f t ⊆ closedBall p (ε / 4) :=
    fun _ hx => ball_subset_closedBall (hball _ hx.1 (hx.2.trans_lt (ht.2.trans_le (min_le_left _ _))))
  exact (diam_le_of_subset_closedBall (by positivity) hsub).trans_lt (by linarith)

/-- Distinct slopes with nonunique maximizers give disjoint open intervals of second
coordinates, each containing a rational. -/
private lemma countable_bad_slopes (K : Set Plane) (A B : Plane → ℝ)
    (hinj : ∀ {x y}, A x = A y → B x = B y → x = y) :
    {s : ℝ | ¬ UniqueMax K (fun x => A x + s * B x)}.Countable := by
  classical
  let Bad := {s : ℝ | ¬ UniqueMax K (fun x => A x + s * B x)}
  have intervals (s : Bad) :
      ∃ x y, x ∈ K ∧ y ∈ K ∧
        (∀ z ∈ K, A z + s.1 * B z ≤ A x + s.1 * B x) ∧
        (∀ z ∈ K, A z + s.1 * B z ≤ A y + s.1 * B y) ∧
        ∃ q : ℚ, B x < (q : ℝ) ∧ (q : ℝ) < B y := by
    have hs := s.property
    change ¬ UniqueMax K (fun x => A x + s.1 * B x) at hs
    unfold UniqueMax at hs
    push Not at hs
    obtain ⟨x, hx, y, hy, hxm, hym, hxy⟩ := hs
    have hne : B x ≠ B y := by
      intro he
      have h1 := hxm y hy
      have h2 := hym x hx
      rw [he] at h1 h2
      exact hxy (hinj (by linarith only [h1, h2]) he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, hx, hy, hxm, hym, exists_rat_btwn h⟩
    · exact ⟨y, x, hy, hx, hym, hxm, exists_rat_btwn h⟩
  choose x y hx hy hxm hym q hxq hqy using intervals
  have hmono : StrictMono q := by
    intro s t hst
    have hst' : s.1 < t.1 := hst
    have hle : B (y s) ≤ B (x t) := by
      have h1 := hym s (x t) (hx t)
      have h2 := hxm t (y s) (hy s)
      by_contra! h
      have hp := mul_pos (sub_pos.mpr hst') (sub_pos.mpr h)
      nlinarith only [h1, h2, hp]
    exact_mod_cast (hqy s).trans_le (hle.trans (hxq t).le)
  exact Set.countable_coe_iff.mp hmono.injective.countable

private lemma countable_bad_directions (K : Set Plane) : {s | ¬ GoodDirection K s}.Countable := by
  classical
  have hplus : {s : ℝ | ¬ UniqueMax K (direction s)}.Countable :=
    countable_bad_slopes K (fun x => x 0) (fun x => x 1) eq_of_coords
  have hminus : {s : ℝ | ¬ UniqueMax K (-direction s : Plane →L[ℝ] ℝ)}.Countable := by
    have he (s : ℝ) : (fun x : Plane => -x 0 + s * (-x 1)) =
        ⇑(-direction s : Plane →L[ℝ] ℝ) := by
      funext x
      simp only [neg_apply, direction_apply]
      ring
    simpa only [he] using
      (countable_bad_slopes K (fun x => -x 0) (fun x => -x 1)
        (fun h0 h1 => eq_of_coords (neg_inj.mp h0) (neg_inj.mp h1)))
  exact (hplus.union hminus).mono fun s hs => not_and_or.mp hs

private lemma exists_good_directions (K : Set Plane) (n : ℕ) :
    ∃ l : List ℝ, l.length = n ∧ l.Nodup ∧ ∀ s ∈ l, GoodDirection K s := by
  classical
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ n ih =>
    obtain ⟨l, hlen, hnd, hgood⟩ := ih
    let B := {s | ¬ GoodDirection K s} ∪ (l.toFinset : Set ℝ)
    have hB : B.Countable :=
      (countable_bad_directions K).union l.toFinset.finite_toSet.countable
    have hne : B ≠ univ := fun he => Set.not_countable_univ (he ▸ hB)
    obtain ⟨s, hs⟩ := nonempty_compl.mpr hne
    have hsgood : GoodDirection K s := by
      by_contra he
      exact hs (Or.inl he)
    have hsl : s ∉ l := fun he => hs (Or.inr (by simpa using he))
    refine ⟨s :: l, by simp [hlen], List.nodup_cons.mpr ⟨hsl, hnd⟩, ?_⟩
    simpa [List.mem_cons, forall_eq_or_imp, hsgood] using hgood

private lemma max_on_upper_of_strict {K : Set Plane} (hK : Convex ℝ K)
    {f g : Plane →L[ℝ] ℝ} {t : ℝ} {y : Plane} (hy : y ∈ K) (ht : t < g y)
    (hmax : ∀ z ∈ upper K g t, f z ≤ f y) : ∀ z ∈ K, f z ≤ f y := by
  intro z hz
  have hycl : y ∈ closure (openSegment ℝ y z) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ y z)
  obtain ⟨w, hw, hwseg⟩ := (mem_closure_iff_nhds.mp hycl) (g ⁻¹' Ioi t)
    ((isOpen_Ioi.preimage g.continuous).mem_nhds ht)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hwseg
  have hi := hmax _ ⟨hK hy hz ha.le hb.le hab, (show t < g _ from hw).le⟩
  simp only [map_add, map_smul, smul_eq_mul] at hi
  have ha' : a = 1 - b := by linarith
  rw [ha'] at hi
  by_contra! hn
  nlinarith only [hi, mul_pos hb (sub_pos.mpr hn)]

private lemma uniqueMax_upper {K : Set Plane} (hK : Convex ℝ K)
    {f g : Plane →L[ℝ] ℝ} {t : ℝ}
    (hinj : ∀ {x y}, f x = f y → g x = g y → x = y)
    (hu : UniqueMax K f) : UniqueMax (upper K g t) f := by
  intro x hx y hy hxm hym
  have he : f x = f y := le_antisymm (hym x hx) (hxm y hy)
  by_cases hxt : t < g x
  · have hm := max_on_upper_of_strict hK hx.1 hxt hxm
    exact hu x hx.1 y hy.1 hm (he ▸ hm)
  by_cases hyt : t < g y
  · have hm := max_on_upper_of_strict hK hy.1 hyt hym
    exact hu x hx.1 y hy.1 (he.symm ▸ hm) hm
  exact hinj he ((le_antisymm hx.2 (le_of_not_gt hxt)).symm.trans
    (le_antisymm hy.2 (le_of_not_gt hyt)))

private lemma goodDirection_upper {K : Set Plane} (hK : Convex ℝ K)
    {s v t : ℝ} (hne : s ≠ v) (hg : GoodDirection K s) :
    GoodDirection (upper K (direction v) t) s := by
  refine ⟨uniqueMax_upper hK (direction_injective_pair hne) hg.1,
    uniqueMax_upper hK ?_ hg.2⟩
  intro x y hxy hv
  exact direction_injective_pair hne (by simpa only [neg_apply, neg_inj] using hxy) hv

private structure Division {n : ℕ} (K : Set Plane) (P : Fin n → Set Plane) : Prop where
  convex : ∀ i, Convex ℝ (P i)
  nonempty_interior : ∀ i, (interior (P i)).Nonempty
  cover : (⋃ i, P i) = K
  disjoint : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))

private lemma Division.subset {n : ℕ} {K : Set Plane} {P : Fin n → Set Plane}
    (hP : Division K P) (i : Fin n) : P i ⊆ K := by
  rw [← hP.cover]
  exact subset_iUnion P i

private lemma Division.cons {n : ℕ} {K A B : Set Plane} {P : Fin n → Set Plane}
    (hP : Division B P) (ha : Convex ℝ A) (hai : (interior A).Nonempty)
    (hcover : A ∪ B = K) (hdis : Disjoint (interior A) (interior B)) :
    Division K (Fin.cons A P) := by
  have hside (i : Fin n) : Disjoint (interior A) (interior (P i)) :=
    hdis.mono_right (interior_mono (hP.subset i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa using ha
    | succ i => simpa using hP.convex i
  · intro i
    induction i using Fin.cases with
    | zero => simpa using hai
    | succ i => simpa using hP.nonempty_interior i
  · rw [iUnion_cons, hP.cover, hcover]
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _
      simpa using hside _
    · intro _
      simpa using (hside _).symm
    · intro h
      simpa using hP.disjoint (Fin.succ_injective _ |>.ne_iff.mp h)

/-- Sliding the first line increases the size of one cap and decreases the optimal
largest piece size of the other. Their common value minimizes the larger of the two. -/
private lemma balanced_division {F : Set Plane → ℝ} (hF : Size F) (l : List ℝ)
    {K : Set Plane} (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hnd : l.Nodup) (hg : ∀ s ∈ l, GoodDirection K s) :
    ∃ P : Fin (l.length + 1) → Set Plane,
      Division K P ∧ (∀ i, IsClosed (P i)) ∧ ∀ i, F (P i) = cost F l K := by
  induction l generalizing K with
  | nil =>
    change ∃ P : Fin 1 → Set Plane, Division K P ∧ (∀ i, IsClosed (P i)) ∧ ∀ i, F (P i) = F K
    refine ⟨fun _ => K, ⟨fun _ => hK, fun _ => hi, iUnion_const K, ?_⟩,
      fun _ => hc.isClosed, fun _ => rfl⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  | cons s rest ih =>
    let f := direction s
    have hsurj : Surjective f := direction_surjective s
    have hb := hc.isBounded
    obtain ⟨p, hp, hpmin⟩ := hc.exists_isMinOn (hi.mono interior_subset) f.continuous.continuousOn
    obtain ⟨q, hq, hqmax⟩ := hc.exists_isMaxOn (hi.mono interior_subset) f.continuous.continuousOn
    have hpq : f p < f q := by
      refine lt_of_le_of_ne (hpmin hq) ?_
      intro he
      have hcap : lower K f (f p) = K :=
        subset_antisymm (lower_subset K f _) fun x hx => ⟨hx, (hqmax hx).trans he.ge⟩
      obtain ⟨x, hx⟩ := hi
      have hx' : x ∈ interior (lower K f (f p)) := by rwa [hcap]
      rw [interior_lower hsurj] at hx'
      exact (not_lt_of_ge (hpmin (interior_subset hx))) (show f x < f p from hx'.2)
    have hgood : GoodDirection K s := hg s (by simp)
    have hrec (t : ℝ) (htp : f p < t) (htq : t < f q) :
        ∃ P : Fin (rest.length + 1) → Set Plane,
          Division (upper K f t) P ∧ (∀ i, IsClosed (P i)) ∧
            ∀ i, F (P i) = cost F rest (upper K f t) := by
      refine ih (hc.inter_right (isClosed_Ici.preimage f.continuous)) (upper_convex hK f t)
        (interiors_cut_nonempty hK hi hsurj hp hq htp htq).2 (List.nodup_cons.mp hnd).2 ?_
      intro v hv
      have hne : v ≠ s := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hv)
      exact goodDirection_upper hK hne (hg v (by simp [hv]))
    let A := fun t : ℝ => F (lower K f t)
    let B := fun t : ℝ => cost F rest (upper K f t)
    have hA : Monotone A := fun a b hab =>
      hF.mono (lower_mono Subset.rfl f hab) (hb.subset (lower_subset K f b))
    have hB : Antitone B := fun a b hab =>
      cost_mono hF rest (upper_mono Subset.rfl f hab) (hb.subset (upper_subset K f a))
    let m := (f p + f q) / 2
    have hpm : f p < m := by dsimp [m]; linarith
    have hmq : m < f q := by dsimp [m]; linarith
    have hmA : 0 < A m :=
      hF.pos (hb.subset (lower_subset K f m)) (interiors_cut_nonempty hK hi hsurj hp hq hpm hmq).1
    have hmB : 0 < B m := by
      obtain ⟨P, hP, _, hPeq⟩ := hrec m hpm hmq
      rw [show B m = F (P 0) from (hPeq 0).symm]
      exact hF.pos ((hb.subset (upper_subset K f m)).subset (hP.subset 0)) (hP.nonempty_interior 0)
    obtain ⟨a, ha, hsmallA⟩ := small_cap hc f hp hpmin hgood.2 hpm hmB
    obtain ⟨b', hb', hsmallB'⟩ := small_cap hc (-f) hq
      (by simpa only [neg_apply, neg_le_neg_iff] using (show ∀ x ∈ K, f x ≤ f q from fun _ hx => hqmax hx))
      (by simpa only [neg_neg] using hgood.1) (b := -m)
      (by simpa only [neg_apply, neg_lt_neg_iff] using hmq) hmA
    change -f q < b' ∧ b' < -m at hb'
    let b := -b'
    have hmb : m < b := by dsimp [b]; linarith only [hb'.2]
    have hbq : b < f q := by dsimp [b]; linarith only [hb'.1]
    have hsmallB : diam (upper K f b) < A m := by
      simpa only [upper_eq_lower_neg, b, neg_neg] using hsmallB'
    have hab : a ≤ b := ha.2.le.trans hmb.le
    have hleft : A a < B a :=
      (hF.le_diam (hb.subset (lower_subset K f a))).trans_lt (hsmallA.trans_le (hB ha.2.le))
    have hright : B b < A b :=
      ((cost_le_size hF rest (hb.subset (upper_subset K f b))).trans
        (hF.le_diam (hb.subset (upper_subset K f b)))).trans_lt
          (hsmallB.trans_le (hA hmb.le))
    have hcont : ContinuousOn (fun t => A t - B t) (Icc a b) := by
      apply ContinuousOn.sub
      · intro t ht
        exact (continuousAt_lower_cost hF [] hK hb f hp (ha.1.trans_le ht.1)).continuousWithinAt
      · intro t ht
        exact (continuousAt_upper_cost hF rest hK hb f hq (ht.2.trans_lt hbq)).continuousWithinAt
    have hzero : (0 : ℝ) ∈ Icc (A a - B a) (A b - B b) :=
      ⟨sub_nonpos.mpr hleft.le, sub_nonneg.mpr hright.le⟩
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab hcont hzero
    have he : A t = B t := sub_eq_zero.mp heq
    have hval : cost F (s :: rest) K = A t := by
      change (⨅ u, max (A u) (B u)) = A t
      apply le_antisymm
      · exact ciInf_le_of_le (cost_bddBelow hF rest K f) t (by rw [← he, max_self])
      · apply le_ciInf
        intro u
        rcases le_total u t with h | h
        · exact (he.le.trans (hB h)).trans (le_max_right _ _)
        · exact (hA h).trans (le_max_left _ _)
    have htp : f p < t := ha.1.trans_le ht.1
    have htq : t < f q := ht.2.trans_lt hbq
    obtain ⟨Q, hQ, hclosed, hsize⟩ := hrec t htp htq
    have hdis : Disjoint (interior (lower K f t)) (interior (upper K f t)) := by
      rw [interior_lower hsurj, interior_upper hsurj, Set.disjoint_left]
      intro x hx hy
      exact lt_asymm (show f x < t from hx.2) (show t < f x from hy.2)
    refine ⟨Fin.cons (lower K f t) Q,
      hQ.cons (lower_convex hK f t) (interiors_cut_nonempty hK hi hsurj hp hq htp htq).1
        (lower_union_upper K f t) hdis, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using lower_closed hc.isClosed f t
      | succ i => simpa using hclosed i
    · intro i
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hval.symm
      | succ i => simpa only [Fin.cons_succ, hval, he] using hsize i

-- The nonempty-interior case is adapted from `interior_hull` in mo-370038.lean.
private lemma interior_closure_subset {C : Set Plane} (hC : Convex ℝ C)
    (hi : (interior C).Nonempty) : interior (closure C) ⊆ C :=
  (hC.interior_closure_eq_interior_of_nonempty_interior hi) ▸ interior_subset

private lemma equal_division {F : Set Plane → ℝ} (hF : Size F)
    {n : ℕ} (hn : 1 ≤ n) {C : Set Plane} (hC : Convex ℝ C)
    (hb : Bornology.IsBounded C) (hi : (interior C).Nonempty) :
    ∃ P : Fin n → Set Plane, Division C P ∧ ∃ r : ℝ, ∀ i, F (P i) = r := by
  obtain ⟨l, hlen, hnd, hg⟩ := exists_good_directions (closure C) (n - 1)
  have hlen' : l.length + 1 = n := by omega
  have hQexists := balanced_division hF l hb.isCompact_closure hC.closure
    (hi.mono (interior_mono subset_closure)) hnd hg
  rw [hlen'] at hQexists
  obtain ⟨Q, hQ, hclosed, hsize⟩ := hQexists
  let P : Fin n → Set Plane := fun i => C ∩ Q i
  have hinc (i : Fin n) : interior (Q i) ⊆ P i := fun _ hx =>
    ⟨interior_closure_subset hC hi (interior_mono (hQ.subset i) hx), interior_subset hx⟩
  have hint (i : Fin n) : interior (P i) = interior (Q i) :=
    subset_antisymm (interior_mono inter_subset_right) (interior_maximal (hinc i) isOpen_interior)
  have hcl (i : Fin n) : closure (P i) = Q i := by
    refine subset_antisymm ((closure_mono inter_subset_right).trans (hclosed i).closure_eq.le) ?_
    calc
      Q i = closure (Q i) := (hclosed i).closure_eq.symm
      _ = closure (interior (Q i)) :=
        ((hQ.convex i).closure_interior_eq_closure_of_nonempty_interior (hQ.nonempty_interior i)).symm
      _ ⊆ closure (P i) := closure_mono (hinc i)
  refine ⟨P, ⟨fun i => hC.inter (hQ.convex i), fun i => hint i ▸ hQ.nonempty_interior i, ?_, ?_⟩,
    cost F l (closure C), ?_⟩
  · change (⋃ i, C ∩ Q i) = C
    rw [← inter_iUnion, hQ.cover, inter_eq_left.mpr subset_closure]
  · intro i j hij
    rw [hint, hint]
    exact hQ.disjoint hij
  · intro i
    rw [← hF.closure (P i), hcl i]
    exact hsize i

end OMA.P_mo_375536

open OMA.P_mo_375536 in
theorem OMA.solution : type_of% @OMA.S_mo_375536.main := by
  intro n hn C hC hb hi
  obtain ⟨P, hP, d, hd⟩ := equal_division diam_size hn hC hb hi
  obtain ⟨Q, hQ, w, hw⟩ := equal_division width_size hn hC hb hi
  refine ⟨⟨P, hP.convex, hP.nonempty_interior, hP.cover, hP.disjoint, d, hd⟩,
    ⟨Q, hQ.convex, hQ.nonempty_interior, hQ.cover, hQ.disjoint, w, ?_⟩⟩
  intro i
  rw [← width_eq (hb.subset (hQ.subset i))]
  exact hw i
