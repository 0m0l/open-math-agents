import OMAStatements.S_arxiv_2406_01773

/-! Ten concurrent normals to a three-dimensional convex polytope. OMA credit: @aliuyar1234. -/

namespace OMA.TenNormals

open Set Filter
open scoped RealInnerProductSpace Topology
open OMA.S_arxiv_2406_01773

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def coordinates : Space ≃L[ℝ] Point :=
  PiLp.continuousLinearEquiv 2 ℝ _

theorem coordinate_inner (u v : Space) :
    ⟪u, v⟫ = ∑ i, coordinates u i * coordinates v i := by
  simp [coordinates, PiLp.inner_apply, mul_comm]

def Normal (P : Set Space) (y z : Space) : Prop :=
  z ∈ P ∧ z ≠ y ∧ ∀ x ∈ P, ⟪z - y, x - z⟫ ≤ 0

theorem normal_coordinates (P : Set Space) (y z : Space) :
    IsNormalBase (coordinates '' P) (coordinates y) (coordinates z) ↔ Normal P y z := by
  simp only [IsNormalBase, Normal, coordinates.injective.mem_set_image,
    ne_eq, coordinates.injective.eq_iff, Set.forall_mem_image, coordinate_inner,
    map_sub, Pi.sub_apply]

theorem normal_convexHull {s : Set Space} {y z : Space} :
    Normal (convexHull ℝ s) y z ↔
      z ∈ convexHull ℝ s ∧ z ≠ y ∧ ∀ x ∈ s, ⟪z - y, x - z⟫ ≤ 0 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun x hx ↦ h.2.2 x (subset_convexHull ℝ s hx)⟩, ?_⟩
  rintro ⟨hz, hne, h⟩
  refine ⟨hz, hne, convexHull_min (t := {x | ⟪z - y, x - z⟫ ≤ 0}) h ?_⟩
  intro u hu v hv a b ha hb hab
  change ⟪z - y, a • u + b • v - z⟫ ≤ 0
  have heq : a • u + b • v - z = a • (u - z) + b • (v - z) := by
    conv_lhs => rw [← one_smul ℝ z, ← hab]
    module
  rw [heq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)

theorem farthest_support {y v w : Space} (h : ‖w - y‖ ≤ ‖v - y‖) :
    ⟪v - y, w - v⟫ ≤ -(‖w - v‖ ^ 2) / 2 := by
  have heq : (v - y) + (w - v) = w - y := by abel
  have hexp := norm_add_sq_real (v - y) (w - v)
  rw [heq] at hexp
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (w - y), norm_nonneg (v - y)] :
    -‖v - y‖ ≤ ‖w - y‖) h]

theorem farthest_strict {y v w : Space} (hne : w ≠ v) (h : ‖w - y‖ ≤ ‖v - y‖) :
    ⟪v - y, w - v⟫ < 0 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [farthest_support h, sq_pos_of_pos hp]


theorem exposed_eq_generated {s F : Set Space} (h : IsExposed ℝ (convexHull ℝ s) F) :
    F = convexHull ℝ (s ∩ F) := by
  let P := convexHull ℝ s
  let G := convexHull ℝ (s ∩ F)
  have hc : Convex ℝ P := convex_convexHull _ _
  have hG : Convex ℝ G := convex_convexHull _ _
  have hGF : G ⊆ F := convexHull_min inter_subset_right (h.convex hc)
  let T := {x ∈ P | x ∈ F → x ∈ G}
  have hs : s ⊆ T := fun x hx ↦ ⟨subset_convexHull ℝ s hx,
    fun hxF ↦ subset_convexHull ℝ (s ∩ F) ⟨hx, hxF⟩⟩
  have hT : Convex ℝ T := by
    refine convex_iff_openSegment_subset.mpr ?_
    intro x hx y hy z hz
    refine ⟨hc.openSegment_subset hx.1 hy.1 hz, fun hzF ↦ ?_⟩
    exact hG.openSegment_subset
      (hx.2 (h.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hzF hz))
      (hy.2 (h.isExtreme.right_mem_of_mem_openSegment hx.1 hy.1 hzF hz)) hz
  exact Subset.antisymm (fun x hx ↦ (convexHull_min hs hT (h.subset hx)).2 hx) hGF

theorem finite_exposed {s : Set Space} (hs : s.Finite) :
    {F | IsExposed ℝ (convexHull ℝ s) F}.Finite := by
  apply (hs.finite_subsets.image (convexHull ℝ)).subset
  intro F hF
  exact ⟨s ∩ F, inter_subset_left, (exposed_eq_generated hF).symm⟩

def leastFace (P : Set Space) (x : Space) : Set Space := ⋂₀ {F | IsExposed ℝ P F ∧ x ∈ F}

theorem mem_leastFace (P : Set Space) (x : Space) : x ∈ leastFace P x :=
  fun _ h ↦ h.2

theorem leastFace_subset {P F : Set Space} {x : Space} (hF : IsExposed ℝ P F) (hx : x ∈ F) :
    leastFace P x ⊆ F := sInter_subset_of_mem ⟨hF, hx⟩

theorem leastFace_exposed {s : Set Space} (hs : s.Finite) {x : Space}
    (hx : x ∈ convexHull ℝ s) :
    IsExposed ℝ (convexHull ℝ s) (leastFace (convexHull ℝ s) x) := by
  classical
  let A := {F | IsExposed ℝ (convexHull ℝ s) F ∧ x ∈ F}
  have hA : A.Finite := (finite_exposed hs).subset fun _ h ↦ h.1
  have hn : A.Nonempty := ⟨_, IsExposed.refl _, hx⟩
  have := IsExposed.sInter (F := hA.toFinset) (hA.toFinset_nonempty.mpr hn)
    (fun F hF ↦ (hA.mem_toFinset.mp hF).1)
  change IsExposed ℝ (convexHull ℝ s) (⋂₀ A)
  rw [← hA.coe_toFinset]
  exact this


private theorem linear_bound_hull {s : Set Space} (l : StrongDual ℝ Space) {c : ℝ}
    (h : ∀ x ∈ s, l x ≤ c) : ∀ x ∈ convexHull ℝ s, l x ≤ c := by
  refine fun x hx ↦ convexHull_min (t := {x | l x ≤ c}) h ?_ hx
  intro u hu v hv a b ha hb hab
  change l (a • u + b • v) ≤ c
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)
    _ = c := by rw [← add_mul, hab, one_mul]

theorem exposed_trans_finite {s F G : Set Space} (hs : s.Finite)
    (hF : IsExposed ℝ (convexHull ℝ s) F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ s) G := by
  intro hg
  obtain ⟨z, hz⟩ := hg
  have hzF := hG.subset hz
  have hzP := hF.subset hzF
  obtain ⟨f, hf⟩ := hF ⟨z, hzF⟩
  obtain ⟨g, hg⟩ := hG ⟨z, hz⟩
  change F = f.toExposed (convexHull ℝ s) at hf
  change G = g.toExposed F at hg
  have hfz : ∀ x ∈ convexHull ℝ s, f x ≤ f z := (hf ▸ hzF : z ∈ f.toExposed _).2
  have hgz : ∀ x ∈ F, g x ≤ g z := (hg ▸ hz : z ∈ g.toExposed F).2
  have hfx {x : Space} (hx : x ∈ convexHull ℝ s) : f x = f z ↔ x ∈ F := by
    refine ⟨fun h ↦ hf.symm ▸ ⟨hx, fun u hu ↦ (hfz _ hu).trans h.ge⟩, ?_⟩
    exact fun h ↦ le_antisymm (hfz _ hx) ((hf ▸ h : x ∈ f.toExposed _).2 _ hzP)
  have hgx {x : Space} (hx : x ∈ F) : g x = g z ↔ x ∈ G := by
    refine ⟨fun h ↦ hg.symm ▸ ⟨hx, fun u hu ↦ (hgz _ hu).trans h.ge⟩, ?_⟩
    exact fun h ↦ le_antisymm (hgz _ hx) ((hg ▸ h : x ∈ g.toExposed _).2 _ hzF)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, x ∉ F →
      f x + t * g x < f z + t * g z := by
    rw [hs.eventually_all]
    intro x hx
    by_cases h : x ∈ F
    · exact Filter.Eventually.of_forall fun _ h' ↦ (h' h).elim
    have hxp := subset_convexHull ℝ s hx
    have hlt : f x < f z := lt_of_le_of_ne (hfz _ hxp) (fun e ↦ h ((hfx hxp).mp e))
    have h₁ : Continuous (fun t : ℝ ↦ f x + t * g x) := by fun_prop
    have h₂ : Continuous (fun t : ℝ ↦ f z + t * g z) := by fun_prop
    exact (h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa using hlt)).mono
      fun _ hh _ ↦ hh
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (htpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  let l := f + t • g
  have eval (x : Space) : l x = f x + t * g x := rfl
  have hle : ∀ x ∈ s, l x ≤ l z := by
    intro x hx
    by_cases hxF : x ∈ F
    · rw [eval, eval, (hfx (hF.subset hxF)).mpr hxF]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgz _ hxF) ht.le)
    · exact (h x hx hxF).le
  have hall := linear_bound_hull l hle
  have eqG {x : Space} (hx : x ∈ s) :
      x ∈ l.toExposed (convexHull ℝ s) ↔ x ∈ G := by
    have hP := subset_convexHull ℝ s hx
    have e : x ∈ l.toExposed (convexHull ℝ s) ↔ l x = l z :=
      ⟨fun h ↦ le_antisymm (hle x hx) (h.2 _ hzP),
       fun heq ↦ ⟨hP, fun u hu ↦ (hall _ hu).trans heq.ge⟩⟩
    rw [e, eval, eval]
    by_cases hxF : x ∈ F
    · rw [(hfx hP).mpr hxF, add_right_inj, mul_right_inj' ht.ne', hgx hxF]
    · exact iff_of_false (h x hx hxF).ne (fun h ↦ hxF (hG.subset h))
  have same : s ∩ l.toExposed (convexHull ℝ s) = (s ∩ F) ∩ G := by
    ext x
    exact ⟨fun ⟨hx, he⟩ ↦ ⟨⟨hx, hG.subset ((eqG hx).mp he)⟩, (eqG hx).mp he⟩,
      fun ⟨⟨hx, _⟩, hg⟩ ↦ ⟨hx, (eqG hx).mpr hg⟩⟩
  refine ⟨l, ?_⟩
  change G = l.toExposed (convexHull ℝ s)
  have hG' : IsExposed ℝ (convexHull ℝ (s ∩ F)) G := exposed_eq_generated hF ▸ hG
  calc G = convexHull ℝ ((s ∩ F) ∩ G) := exposed_eq_generated hG'
       _ = _ := by
         rw [← same]
         exact (exposed_eq_generated (ContinuousLinearMap.toExposed.isExposed (l := l))).symm

end OMA.TenNormals

/-! ## Dimensions and endpoints -/

namespace OMA.TenNormals

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def affineDim (S : Set E) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

theorem affineDim_eq_zero_iff {S : Set E} : affineDim S = 0 ↔ S.Subsingleton := by
  rw [affineDim, direction_affineSpan, ← vectorSpan_eq_bot_iff_subsingleton (k := ℝ)]
  exact Submodule.finrank_eq_zero

theorem exposed_affineDim_lt {Q F : Set E} (h : IsExposed ℝ Q F)
    (hn : F.Nonempty) (hp : F ≠ Q) : affineDim F < affineDim Q := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨l, hl⟩ := h ⟨z, hz⟩
  change F = l.toExposed Q at hl
  have hm := (hl ▸ hz : z ∈ l.toExposed Q).2
  have he : EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ E (l z)) F := fun w hw ↦
    le_antisymm (hm w (h.subset hw)) ((hl ▸ hw : w ∈ l.toExposed Q).2 _ (h.subset hz))
  apply Submodule.finrank_lt_finrank_of_lt
  apply AffineSubspace.direction_lt_of_nonempty _ ⟨z, subset_affineSpan ℝ _ hz⟩
  refine lt_of_le_of_ne (affineSpan_mono ℝ h.subset) ?_
  intro hspan
  apply hp
  refine Subset.antisymm h.subset fun x hx ↦ ?_
  have hxs : x ∈ affineSpan ℝ F := hspan.symm ▸ subset_affineSpan ℝ Q hx
  have ex : l x = l z := AffineMap.eqOn_affineSpan he hxs
  exact hl.symm ▸ ⟨hx, fun w hw ↦ (hm w hw).trans ex.ge⟩

theorem affineDim_le_ambient (S : Set E) : affineDim S ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

theorem polygon_face_dimension {Q F : Set E} (hd : affineDim Q ≤ 2)
    (h : IsExposed ℝ Q F) (hn : F.Nonempty) (hp : F ≠ Q) :
    affineDim F = 0 ∨ affineDim F = 1 := by
  have := exposed_affineDim_lt h hn hp
  omega

theorem affineDim_one_coordinate {Q : Set E} (hd : affineDim Q = 1) (hn : Q.Nonempty) :
    ∃ l : StrongDual ℝ E, InjOn l Q := by
  obtain ⟨p, hp⟩ := hn
  have hc : Collinear ℝ Q := collinear_iff_finrank_le_one.mpr (by
    unfold affineDim at hd
    rw [direction_affineSpan] at hd
    exact hd.le)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp).mp hc
  refine ⟨innerSL ℝ v, ?_⟩
  intro a ha b hb he
  obtain ⟨r, rfl⟩ := hv a ha
  obtain ⟨t, rfl⟩ := hv b hb
  by_cases hz : v = 0
  · simp [hz]
  change ⟪v, r • v + p⟫ = ⟪v, t • v + p⟫ at he
  simp only [inner_add_right, real_inner_smul_right, add_left_inj] at he
  rw [mul_right_cancel₀ (real_inner_self_pos.mpr hz).ne' he]

theorem compact_affineDim_one_endpoints {Q : Set E} (hd : affineDim Q = 1)
    (hn : Q.Nonempty) (hk : IsCompact Q) (hc : Convex ℝ Q) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ Q = segment ℝ a b ∧
      IsExposed ℝ Q {a} ∧ IsExposed ℝ Q {b} := by
  obtain ⟨l, hi⟩ := affineDim_one_coordinate hd hn
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hn l.continuous.continuousOn
  obtain ⟨b, hb, hmax⟩ := hk.exists_isMaxOn hn l.continuous.continuousOn
  have hle : l a ≤ l b := hmin hb
  have hseg : segment ℝ a b ⊆ Q := hc.segment_subset ha hb
  refine ⟨a, ha, b, hb, ?_, Subset.antisymm ?_ hseg, ?_, ?_⟩
  · rintro rfl
    have hz : Q.Subsingleton := fun x hx y hy ↦ hi hx hy
      ((le_antisymm (hmax hx) (hmin hx)).trans (le_antisymm (hmax hy) (hmin hy)).symm)
    have := affineDim_eq_zero_iff.mpr hz
    omega
  · intro x hx
    have ht : l x ∈ segment ℝ (l a) (l b) := (segment_eq_Icc hle).symm ▸ ⟨hmin hx, hmax hx⟩
    change l x ∈ segment ℝ (l.toLinearMap.toAffineMap a) (l.toLinearMap.toAffineMap b) at ht
    rw [← image_segment _ l.toLinearMap.toAffineMap] at ht
    obtain ⟨w, hw, he⟩ := ht
    exact hi (hseg hw) hx he ▸ hw
  · intro _
    refine ⟨-l, Set.ext fun x ↦ ?_⟩
    change x = a ↔ x ∈ Q ∧ ∀ w ∈ Q, -l w ≤ -l x
    exact ⟨fun e ↦ e ▸ ⟨ha, fun _ hw ↦ neg_le_neg (hmin hw)⟩,
      fun ⟨hx, h⟩ ↦ hi hx ha (le_antisymm (neg_le_neg_iff.mp (h a ha)) (hmin hx))⟩
  · intro _
    refine ⟨l, Set.ext fun x ↦ ?_⟩
    change x = b ↔ x ∈ Q ∧ ∀ w ∈ Q, l w ≤ l x
    exact ⟨fun e ↦ e ▸ ⟨hb, fun _ hw ↦ hmax hw⟩,
      fun ⟨hx, h⟩ ↦ hi hx hb (le_antisymm (hmax hx) (h b hb))⟩

end OMA.TenNormals

/-! ## Tangent rays and positive sections -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

theorem finite_hull_extreme_generators {s : Set Space} (hs : s.Finite) :
    ((convexHull ℝ s).extremePoints ℝ).Finite ∧
      convexHull ℝ ((convexHull ℝ s).extremePoints ℝ) = convexHull ℝ s := by
  have hf := hs.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  exact ⟨hf, (hf.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq.symm.trans
    (closure_convexHull_extremePoints (hs.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull _ _))⟩

theorem vertex_positive_form {s : Set Space} {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    ∃ l : StrongDual ℝ Space, ∀ x ∈ s, x ≠ v → 0 < l (x - v) := by
  obtain ⟨f, hf⟩ := hv (singleton_nonempty v)
  change ({v} : Set Space) = f.toExposed (convexHull ℝ s) at hf
  have hm := (hf ▸ mem_singleton v : v ∈ f.toExposed _).2
  refine ⟨-f, fun x hx hn ↦ ?_⟩
  have hxP := subset_convexHull ℝ s hx
  have hlt : f x < f v := lt_of_le_of_ne (hm x hxP) fun he ↦ hn (mem_singleton_iff.mp (hf.symm ▸
    (show x ∈ f.toExposed (convexHull ℝ s) from ⟨hxP, fun w hw ↦ (hm w hw).trans he.ge⟩)))
  simpa [map_sub] using hlt

def outgoingVectors (s : Set Space) (v : Space) := (fun x ↦ x - v) '' (s \ {v})

noncomputable def vertexForm (s : Set Space) (v : Space) : StrongDual ℝ Space :=
  if h : IsExposed ℝ (convexHull ℝ s) {v} then (vertex_positive_form h).choose else 0

theorem vertexForm_pos {s : Set Space} {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    ∀ x ∈ outgoingVectors s v, 0 < vertexForm s v x := by
  rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
  simpa [vertexForm, hv] using (vertex_positive_form hv).choose_spec x hx hne

noncomputable def normalizedSection (l : StrongDual ℝ Space) (T : Set Space) : Set Space :=
  (fun x ↦ (l x)⁻¹ • x) '' T

noncomputable def vertexSection (s : Set Space) (v : Space) : Set Space :=
  convexHull ℝ (normalizedSection (vertexForm s v) (outgoingVectors s v))

end OMA.TenNormals

/-! ## The order isomorphism at a vertex -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

variable {s : Set Space} {v : Space}

noncomputable def radialPoint (s : Set Space) (v x : Space) :=
  (vertexForm s v (x - v))⁻¹ • (x - v)

def sectionGenerators (s : Set Space) (v : Space) : Set Space :=
  radialPoint s v '' (s \ {v})

theorem vertexSection_eq (s : Set Space) (v : Space) :
    vertexSection s v = convexHull ℝ (sectionGenerators s v) := by
  unfold vertexSection normalizedSection outgoingVectors sectionGenerators
  rw [image_image]
  rfl

theorem radialPoint_mem {x : Space} (hx : x ∈ s) (hne : x ≠ v) :
    radialPoint s v x ∈ vertexSection s v := by
  rw [vertexSection_eq]
  exact subset_convexHull ℝ _ ⟨x, ⟨hx, hne⟩, rfl⟩

theorem radialPoint_level (hv : IsExposed ℝ (convexHull ℝ s) {v}) {x : Space}
    (hx : x ∈ s) (hne : x ≠ v) : vertexForm s v (radialPoint s v x) = 1 := by
  have hp := vertexForm_pos hv (x-v) ⟨x, ⟨hx, hne⟩, rfl⟩
  exact (map_smul (vertexForm s v) _ _).trans (inv_mul_cancel₀ hp.ne')

theorem radialPoint_eval (hv : IsExposed ℝ (convexHull ℝ s) {v}) (f : StrongDual ℝ Space)
    {x : Space} (hx : x ∈ s) (hne : x ≠ v) :
    f (radialPoint s v x) ≤ 0 ↔ f x ≤ f v := by
  have hp := vertexForm_pos hv (x-v) ⟨x, ⟨hx, hne⟩, rfl⟩
  rw [radialPoint, map_smul, smul_eq_mul, map_sub f]
  constructor
  · intro h
    by_contra! hlt
    exact (mul_pos (inv_pos.mpr hp) (sub_pos.mpr hlt)).not_ge h
  · exact fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (sub_nonpos.mpr h)

theorem radialPoint_eval_zero (hv : IsExposed ℝ (convexHull ℝ s) {v}) (f : StrongDual ℝ Space)
    {x : Space} (hx : x ∈ s) (hne : x ≠ v) :
    f (radialPoint s v x) = 0 ↔ f x = f v := by
  have hp := vertexForm_pos hv (x-v) ⟨x, ⟨hx, hne⟩, rfl⟩
  rw [radialPoint, map_smul, smul_eq_mul, map_sub f, mul_eq_zero, or_iff_right (inv_ne_zero hp.ne'), sub_eq_zero]

theorem exposed_level {P : Set Space} (f : StrongDual ℝ Space) (c : ℝ)
    (h : ∀ x ∈ P, f x ≤ c) : IsExposed ℝ P {x ∈ P | f x = c} := by
  rintro ⟨v, hv, he⟩
  refine ⟨f, Set.ext fun x ↦ ?_⟩
  change x ∈ P ∧ f x = c ↔ x ∈ P ∧ ∀ z ∈ P, f z ≤ f x
  exact and_congr_right fun hx ↦ ⟨fun e z hz ↦ e ▸ h z hz,
    fun hm ↦ le_antisymm (h x hx) (he ▸ hm v hv)⟩

def vertexFaceTrace (s : Set Space) (v : Space) (F B : Set Space) : Prop :=
  ∀ x ∈ s, x ≠ v → (x ∈ F ↔ radialPoint s v x ∈ B)

theorem vertexFaceTrace_down (hv : IsExposed ℝ (convexHull ℝ s) {v}) {F : Set Space}
    (hF : IsExposed ℝ (convexHull ℝ s) F) (hvF : v ∈ F) :
    ∃ B, IsExposed ℝ (vertexSection s v) B ∧ vertexFaceTrace s v F B := by
  obtain ⟨f, hf⟩ := hF ⟨v, hvF⟩
  change F = f.toExposed (convexHull ℝ s) at hf
  have hm := (hf ▸ hvF : v ∈ f.toExposed _).2
  have hbound : vertexSection s v ⊆ {u | f u ≤ 0} := by
    rw [vertexSection_eq]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear 0)
    rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
    exact (radialPoint_eval hv f hx hne).mpr (hm x (subset_convexHull ℝ s hx))
  refine ⟨_, exposed_level f 0 hbound, fun x hx hne ↦ ?_⟩
  have hxP := subset_convexHull ℝ s hx
  change x ∈ F ↔ radialPoint s v x ∈ vertexSection s v ∧ f (radialPoint s v x) = 0
  rw [and_iff_right (radialPoint_mem hx hne), radialPoint_eval_zero hv f hx hne]
  exact ⟨fun h ↦ le_antisymm (hm x hxP) ((hf ▸ h : x ∈ f.toExposed _).2 _ (hF.subset hvF)),
    fun h ↦ hf.symm ▸ ⟨hxP, fun z hz ↦ (hm _ hz).trans h.ge⟩⟩

theorem vertexFaceTrace_up (hv : IsExposed ℝ (convexHull ℝ s) {v}) {B : Set Space}
    (hB : IsExposed ℝ (vertexSection s v) B) :
    ∃ F, IsExposed ℝ (convexHull ℝ s) F ∧ v ∈ F ∧ vertexFaceTrace s v F B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨{v}, hv, rfl, fun _ _ hne ↦ iff_of_false hne id⟩
  obtain ⟨f, hf⟩ := hB ⟨b, hb⟩
  change B = f.toExposed (vertexSection s v) at hf
  have hm := (hf ▸ hb : b ∈ f.toExposed _).2
  let g := f - f b • vertexForm s v
  have ev (x) (hx : x ∈ s) (hne : x ≠ v) :
      g (radialPoint s v x) = f (radialPoint s v x) - f b := by
    simp [g, radialPoint_level hv hx hne]
  have hbound : convexHull ℝ s ⊆ {x | g x ≤ g v} := by
    apply convexHull_min _ (convex_halfSpace_le g.toLinearMap.isLinear _)
    intro x hx
    by_cases h : x = v
    · subst x
      exact le_refl (g v)
    · apply (radialPoint_eval hv g hx h).mp
      rw [ev x hx h]
      exact sub_nonpos.mpr (hm _ (radialPoint_mem hx h))
  refine ⟨_, exposed_level g (g v) hbound, ⟨hv.subset rfl, rfl⟩, fun x hx hne ↦ ?_⟩
  change x ∈ convexHull ℝ s ∧ g x = g v ↔ radialPoint s v x ∈ B
  rw [and_iff_right (subset_convexHull ℝ s hx), ← radialPoint_eval_zero hv g hx hne,
    ev x hx hne, sub_eq_zero]
  have hr := radialPoint_mem hx hne
  exact ⟨fun h ↦ hf.symm ▸ ⟨hr, fun z hz ↦ (hm _ hz).trans h.ge⟩,
    fun h ↦ le_antisymm (hm _ hr) ((hf ▸ h : _ ∈ f.toExposed _).2 _ (hB.subset hb))⟩

theorem trace_inclusion {F H B D : Set Space} (hF : IsExposed ℝ (convexHull ℝ s) F)
    (hH : IsExposed ℝ (convexHull ℝ s) H) (hvH : v ∈ H)
    (hB : IsExposed ℝ (vertexSection s v) B) (hD : IsExposed ℝ (vertexSection s v) D)
    (hFB : vertexFaceTrace s v F B) (hHD : vertexFaceTrace s v H D) :
    F ⊆ H ↔ B ⊆ D := by
  constructor
  · intro h
    rw [vertexSection_eq] at hB
    rw [exposed_eq_generated hB]
    apply convexHull_min _ (hD.convex (vertexSection_eq s v ▸ convex_convexHull ℝ _))
    rintro _ ⟨⟨x, ⟨hx, hne⟩, rfl⟩, hb⟩
    exact (hHD x hx hne).mp (h ((hFB x hx hne).mpr hb))
  · intro h
    rw [exposed_eq_generated hF]
    apply convexHull_min _ (hH.convex (convex_convexHull _ _))
    rintro x ⟨hx, hf⟩
    by_cases he : x = v
    · exact he ▸ hvH
    · exact (hHD x hx he).mpr (h ((hFB x hx he).mp hf))

/-- Faces containing the vertex correspond to all exposed faces of its section, including the empty face. -/
noncomputable def vertexSectionOrderIso (s : Set Space) (v : Space)
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    {F : Set Space // IsExposed ℝ (convexHull ℝ s) F ∧ v ∈ F} ≃o
      {B : Set Space // IsExposed ℝ (vertexSection s v) B} where
  toFun F := ⟨_, (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec.1⟩
  invFun B := ⟨_, (vertexFaceTrace_up hv B.property).choose_spec.1,
    (vertexFaceTrace_up hv B.property).choose_spec.2.1⟩
  left_inv F := by
    obtain ⟨hB, ht⟩ := (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec
    obtain ⟨hG, hvG, hu⟩ := (vertexFaceTrace_up hv hB).choose_spec
    apply Subtype.ext
    exact Subset.antisymm ((trace_inclusion hG F.property.1 F.property.2 hB hB hu ht).mpr .rfl)
      ((trace_inclusion F.property.1 hG hvG hB hB ht hu).mpr .rfl)
  right_inv B := by
    obtain ⟨hF, hvF, ht⟩ := (vertexFaceTrace_up hv B.property).choose_spec
    obtain ⟨hG, hu⟩ := (vertexFaceTrace_down hv hF hvF).choose_spec
    apply Subtype.ext
    exact Subset.antisymm ((trace_inclusion hF hF hvF hG B.property hu ht).mp .rfl)
      ((trace_inclusion hF hF hvF B.property hG ht hu).mp .rfl)
  map_rel_iff' := by
    intro F H
    obtain ⟨hB, ht⟩ := (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec
    obtain ⟨hD, hu⟩ := (vertexFaceTrace_down hv H.property.1 H.property.2).choose_spec
    exact (trace_inclusion F.property.1 H.property.1 H.property.2 hB hD ht hu).symm

end OMA.TenNormals

/-! ## Dimension under central projection -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

theorem affineDim_level_span {B : Set Space} (l : StrongDual ℝ Space) (hn : B.Nonempty)
    (hl : ∀ b ∈ B, l b = 1) :
    Module.finrank ℝ (Submodule.span ℝ B) = affineDim B + 1 := by
  obtain ⟨b, hb⟩ := hn
  have hv := vectorSpan_eq_span_vsub_set_right ℝ hb
  have hin : vectorSpan ℝ B ≤ Submodule.span ℝ B := by
    rw [hv, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.span ℝ B).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hb)
  have hk : vectorSpan ℝ B ≤ l.ker := by
    rw [hv, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change l (x-b) = 0
    simp [map_sub, hl x hx, hl b hb]
  have hlt : vectorSpan ℝ B < Submodule.span ℝ B := lt_of_le_of_ne hin (fun he ↦ by
    have hz : l b = 0 := hk (he ▸ Submodule.subset_span hb)
    simp [hl b hb] at hz)
  have hup := finrank_vectorSpan_insert_le_set ℝ B (0 : Space)
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_insert _ _)] at hup
  have hi : (fun x : Space ↦ x -ᵥ (0 : Space)) = id := funext fun x ↦ sub_zero x
  rw [hi, image_id, Submodule.span_insert_zero] at hup
  unfold affineDim
  rw [direction_affineSpan]
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

theorem vertexSection_level {s : Set Space} {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    ∀ x ∈ vertexSection s v, vertexForm s v x = 1 := by
  rw [vertexSection_eq]
  apply convexHull_min _ (convex_hyperplane (vertexForm s v).toLinearMap.isLinear 1)
  rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
  exact radialPoint_level hv hx hne

theorem trace_direction {s : Set Space} {v : Space} {F B : Set Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hF : IsExposed ℝ (convexHull ℝ s) F) (hvF : v ∈ F)
    (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B) :
    (affineSpan ℝ F).direction = Submodule.span ℝ B := by
  have hvs : v ∈ s := extremePoints_convexHull_subset hv.isExtreme.mem_extremePoints
  rw [exposed_eq_generated hF, affineSpan_convexHull, direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right_ne ℝ (show v ∈ s ∩ F from ⟨hvs, hvF⟩)]
  let W := Submodule.span ℝ ((· -ᵥ v) '' ((s ∩ F) \ {v}))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨⟨hx, hxf⟩, hne⟩, rfl⟩
    have hnorm := vertexForm_pos hv (x-v) ⟨x, ⟨hx,hne⟩, rfl⟩
    have hm := (Submodule.span ℝ B).smul_mem (vertexForm s v (x-v))
      (Submodule.subset_span ((ht x hx hne).mp hxf))
    change x - v ∈ Submodule.span ℝ B
    simpa only [radialPoint, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] using hm
  · change Submodule.span ℝ B ≤ W
    rw [Submodule.span_le]
    rw [vertexSection_eq] at hB
    rw [exposed_eq_generated hB]
    apply convexHull_min _ W.convex
    rintro _ ⟨⟨x, ⟨hx,hne⟩,rfl⟩,hb⟩
    exact W.smul_mem _ (Submodule.subset_span ⟨x, ⟨⟨hx,(ht x hx hne).mpr hb⟩,hne⟩,rfl⟩)

theorem vertexSection_rank_shift {s : Set Space} {v : Space} {F B : Set Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hF : IsExposed ℝ (convexHull ℝ s) F) (hvF : v ∈ F)
    (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B) (hn : B.Nonempty) :
    affineDim F = affineDim B + 1 := by
  change Module.finrank ℝ (affineSpan ℝ F).direction = _
  rw [trace_direction hv hF hvF hB ht]
  exact affineDim_level_span _ hn (fun x hx ↦ vertexSection_level hv x (hB.subset hx))

theorem vertexSection_dim {s : Set Space} {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hd : 0 < affineDim (convexHull ℝ s)) :
    affineDim (convexHull ℝ s) = affineDim (vertexSection s v) + 1 := by
  have ht : vertexFaceTrace s v (convexHull ℝ s) (vertexSection s v) := fun x hx hne ↦
    iff_of_true (subset_convexHull ℝ s hx) (radialPoint_mem hx hne)
  apply vertexSection_rank_shift hv (IsExposed.refl _) (hv.subset rfl) (IsExposed.refl _) ht
  by_contra! he
  have h := trace_direction hv (IsExposed.refl _) (hv.subset rfl) (IsExposed.refl _) ht
  simp [he] at h
  unfold affineDim at hd
  rw [affineSpan_convexHull, h] at hd
  simp at hd

end OMA.TenNormals

/-! ## Edges and vertices -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

def polygonVertices {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Set E) := P.extremePoints ℝ

def polygonEdges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) : Set (Set E) :=
  {E | IsExposed ℝ P E ∧ affineDim E = 1}

theorem finite_vertex_iff_exposed {s : Set Space} (hs : s.Finite) {v : Space} :
    v ∈ polygonVertices (convexHull ℝ s) ↔ IsExposed ℝ (convexHull ℝ s) {v} := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h.isExtreme.mem_extremePoints⟩
  have hvP := extremePoints_subset hv
  have hout := ((convex_convexHull ℝ s).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hv).2
  have hn : v ∉ convexHull ℝ (s \ {v}) := fun h ↦ hout
    (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ s)) h)
  obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hs.sdiff (t := {v})).isCompact_convexHull (𝕜 := ℝ)).isClosed hn
  have hlt (x) (hx : x ∈ s) (hne : x ≠ v) : f x < f v := (hf _ (subset_convexHull ℝ _ ⟨hx,hne⟩)).trans hc
  have hb : convexHull ℝ s ⊆ {x | f x ≤ f v} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    intro x hx
    by_cases h : x = v
    · exact h.symm ▸ le_refl (f x)
    · exact (hlt x hx h).le
  let G := {x ∈ convexHull ℝ s | f x = f v}
  have hg : IsExposed ℝ (convexHull ℝ s) G := exposed_level f (f v) hb
  have he : G = {v} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (show v ∈ G from ⟨hvP,rfl⟩))
    rw [exposed_eq_generated hg]
    apply convexHull_min _ (convex_singleton _)
    rintro x ⟨hx, h⟩
    by_contra hn
    exact (hlt x hx hn).ne h.2
  exact he ▸ hg

theorem affineDim_one_vertices {s E : Set Space} (hs : s.Finite) (he : E ∈ polygonEdges (convexHull ℝ s)) :
    ∃ a b : Space, a ≠ b ∧ E = segment ℝ a b ∧ E ∩ polygonVertices (convexHull ℝ s) = {a,b} := by
  obtain ⟨hE, hd⟩ := he
  have hn : E.Nonempty := by
    by_contra! h
    have := affineDim_eq_zero_iff.mpr (h ▸ subsingleton_empty : E.Subsingleton)
    omega
  have hk := hE.isCompact (hs.isCompact_convexHull (𝕜 := ℝ))
  obtain ⟨a,ha,b,hb,hab,he,hexA,hexB⟩ := compact_affineDim_one_endpoints hd hn hk (hE.convex (convex_convexHull _ _))
  refine ⟨a,b,hab,he,Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, hv⟩
    have h := (mem_extremePoints_iff_forall_segment.mp hv).2 a (hE.subset ha) b (hE.subset hb) (he ▸ hx)
    exact h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
  · rintro x (rfl | hx)
    · exact ⟨ha,(exposed_trans_finite hs hE hexA).isExtreme.mem_extremePoints⟩
    · obtain rfl : x = b := hx
      exact ⟨hb,(exposed_trans_finite hs hE hexB).isExtreme.mem_extremePoints⟩

theorem trace_nonempty_of_dim_pos {s : Set Space} {v : Space} {F B : Set Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hF : IsExposed ℝ (convexHull ℝ s) F) (hvF : v ∈ F)
    (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B)
    (hd : 0 < affineDim F) : B.Nonempty := by
  by_contra! he
  have h := trace_direction hv hF hvF hB ht
  rw [he, Submodule.span_empty] at h
  unfold affineDim at hd
  rw [h] at hd
  simp at hd

def incidentEdges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) (v : E) := {E ∈ polygonEdges P | v ∈ E}

noncomputable def edgeSectionVertexEquiv {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    incidentEdges (convexHull ℝ s) v ≃ polygonVertices (vertexSection s v) := by
  let Q := vertexSection s v
  let X := {F : Set Space // IsExposed ℝ (convexHull ℝ s) F ∧ v ∈ F}
  let Y := {B : Set Space // IsExposed ℝ Q B}
  let iso := vertexSectionOrderIso s v hv
  have spec (F : X) : vertexFaceTrace s v F.val (iso F).val :=
    (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec.2
  have spec' (B : Y) : vertexFaceTrace s v (iso.symm B).val B.val := by
    simpa using spec (iso.symm B)
  have he (E : incidentEdges (convexHull ℝ s) v) :
      ∃ u : polygonVertices Q, (iso ⟨E.val,E.property.1.1,E.property.2⟩).val = {u.val} := by
    let F : X := ⟨E.val,E.property.1.1,E.property.2⟩
    have hd := E.property.1.2
    have hn := trace_nonempty_of_dim_pos hv F.property.1 F.property.2 (iso F).property (spec F)
      (by change 0 < affineDim E.val; omega)
    have hshift := vertexSection_rank_shift hv F.property.1 F.property.2 (iso F).property (spec F) hn
    change affineDim E.val = _ at hshift
    have hsub := affineDim_eq_zero_iff.mp (show affineDim (iso F).val = 0 by omega)
    obtain ⟨u,hu⟩ := hn
    have heq : (iso F).val = {u} := hsub.eq_singleton_of_mem hu
    exact ⟨⟨u,(show IsExposed ℝ Q {u} from heq ▸ (iso F).property).isExtreme.mem_extremePoints⟩,heq⟩
  have hb (u : polygonVertices Q) : IsExposed ℝ Q {u.val} := by
    have h := u.property
    change u.val ∈ polygonVertices (vertexSection s v) at h
    change IsExposed ℝ (vertexSection s v) {u.val}
    rw [vertexSection_eq] at h ⊢
    exact (finite_vertex_iff_exposed ((hs.sdiff (t := {v})).image _)).mp h
  let back (u : polygonVertices Q) : incidentEdges (convexHull ℝ s) v := by
    let B : Y := ⟨{u.val},hb u⟩
    have hshift := vertexSection_rank_shift hv (iso.symm B).property.1 (iso.symm B).property.2
      B.property (spec' B) (singleton_nonempty u.val)
    have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := u.val))
    exact ⟨(iso.symm B).val,⟨(iso.symm B).property.1,by simpa only [B,h0,zero_add] using hshift⟩,(iso.symm B).property.2⟩
  refine ⟨fun E ↦ (he E).choose,back,?_,?_⟩
  · intro E
    apply Subtype.ext
    have heq := (he E).choose_spec
    let F : X := ⟨E.val,E.property.1.1,E.property.2⟩
    have h := congrArg (fun B : Y ↦ (iso.symm B).val)
      (show iso F = ⟨{(he E).choose.val},hb _⟩ from Subtype.ext heq)
    exact (by simpa [back,F] using h.symm)
  · intro u
    apply Subtype.ext
    have heq := (he (back u)).choose_spec
    have hg : iso ⟨(back u).val,(back u).property.1.1,(back u).property.2⟩ =
        (⟨{u.val},hb u⟩ : Y) := iso.apply_symm_apply _
    exact singleton_injective (heq.symm.trans (congrArg Subtype.val hg))

theorem polygon_vertex_degree_two {s : Set Space} (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    {v : Space} (hv : v ∈ polygonVertices (convexHull ℝ s)) : (incidentEdges (convexHull ℝ s) v).ncard = 2 := by
  have hv' := (finite_vertex_iff_exposed hs).mp hv
  have hshift := vertexSection_dim hv' (by omega)
  have hdQ : affineDim (vertexSection s v) = 1 := by omega
  have hfin : (sectionGenerators s v).Finite := (hs.sdiff (t := {v})).image _
  have hedge : vertexSection s v ∈ polygonEdges (convexHull ℝ (sectionGenerators s v)) :=
    ⟨vertexSection_eq s v ▸ IsExposed.refl _,hdQ⟩
  obtain ⟨a,b,hab,_,hh⟩ := affineDim_one_vertices hfin hedge
  rw [← vertexSection_eq, inter_eq_right.mpr (show polygonVertices (vertexSection s v) ⊆ vertexSection s v from extremePoints_subset)] at hh
  calc
    _ = (polygonVertices (vertexSection s v)).ncard := Nat.card_congr (edgeSectionVertexEquiv hs hv')
    _ = 2 := hh ▸ ncard_pair hab

end OMA.TenNormals

/-! ## Heights and monotone edge paths -/

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

theorem finite_injective_height {T : Set Space} (ht : T.Finite) :
    ∃ f : StrongDual ℝ Space, InjOn f T := by
  let D := {w ∈ (fun p : Space × Space ↦ p.1 - p.2) '' (T ×ˢ T) | w ≠ 0}
  have : Finite D := ((ht.prod ht).image _).subset (fun _ hw ↦ hw.1)
  let K (d : D) := (innerSL ℝ d.val).ker
  have hn (d : D) : K d ≠ ⊤ := by
    intro he
    have hz : d.val ∈ K d := he ▸ Submodule.mem_top
    exact (real_inner_self_pos.mpr d.property.2).ne' hz
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hn
  refine ⟨innerSL ℝ a,fun x hx y hy he ↦ ?_⟩
  by_contra hne
  let d : D := ⟨x-y, ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩,sub_ne_zero.mpr hne⟩⟩
  apply ha d
  change ⟪x-y,a⟫ = 0
  rw [real_inner_comm, inner_sub_right, sub_eq_zero]
  exact he

/-- Break height ties on a finite set while preserving every original strict comparison. -/
theorem refine_vertex_height {T : Set Space} (ht : T.Finite) (f : StrongDual ℝ Space) :
    ∃ g : StrongDual ℝ Space, InjOn g T ∧ ∀ x ∈ T, ∀ y ∈ T, f x < f y → g x < g y := by
  obtain ⟨l,hl⟩ := finite_injective_height ht
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ T, ∀ y ∈ T, f x < f y →
      f x + t * l x < f y + t * l y := by
    rw [ht.eventually_all]
    intro x hx
    rw [ht.eventually_all]
    intro y hy
    by_cases hlt : f x < f y
    · have h₁ : Continuous (fun t : ℝ ↦ f x + t * l x) := by fun_prop
      have h₂ : Continuous (fun t : ℝ ↦ f y + t * l y) := by fun_prop
      exact (h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa using hlt)).mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ he ↦ (hlt he).elim
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',h⟩ := (htpos.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨f + t • l,fun x hx y hy he ↦ ?_,h⟩
  change f x + t * l x = f y + t * l y at he
  rcases lt_trichotomy (f x) (f y) with hlt | hEq | hgt
  · exact ((h x hx y hy hlt).ne he).elim
  · rw [hEq,add_right_inj,mul_right_inj' ht'.ne'] at he
    exact hl hx hy he
  · exact ((h y hy x hx hgt).ne he.symm).elim

theorem local_max_of_edge_bounds {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : v ∈ polygonVertices (convexHull ℝ s)) (f : StrongDual ℝ Space)
    (h : ∀ E ∈ incidentEdges (convexHull ℝ s) v, ∀ x ∈ E, f x ≤ f v) :
    ∀ x ∈ convexHull ℝ s, f x ≤ f v := by
  have hv' := (finite_vertex_iff_exposed hs).mp hv
  let T := sectionGenerators s v
  have ht : T.Finite := (hs.sdiff (t := {v})).image _
  obtain ⟨_,hg⟩ := finite_hull_extreme_generators ht
  have hQ : vertexSection s v ⊆ {w | f w ≤ 0} := by
    rw [vertexSection_eq, ← hg]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear 0)
    intro w hw
    have hwQ : IsExposed ℝ (vertexSection s v) {w} := by
      rw [vertexSection_eq]
      exact (finite_vertex_iff_exposed ht).mp hw
    obtain ⟨F,hF,hvF,htrace⟩ := vertexFaceTrace_up hv' hwQ
    have hdim := vertexSection_rank_shift hv' hF hvF hwQ htrace (singleton_nonempty w)
    have hzero := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := w))
    have hE : F ∈ incidentEdges (convexHull ℝ s) v := ⟨⟨hF,by omega⟩,hvF⟩
    obtain ⟨x, ⟨hx,hne⟩, he⟩ := extremePoints_convexHull_subset hw
    have hxF := (htrace x hx hne).mpr (mem_singleton_iff.mpr he)
    exact he ▸ (radialPoint_eval hv' f hx hne).mpr (h F hE x hxF)
  apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
  intro x hx
  by_cases he : x = v
  · subst x
    exact le_refl (f v)
  · exact (radialPoint_eval hv' f hx he).mp (hQ (radialPoint_mem hx he))

theorem upward_edge {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : v ∈ polygonVertices (convexHull ℝ s)) (f : StrongDual ℝ Space)
    (h : ∃ w ∈ convexHull ℝ s, f v < f w) :
    ∃ E ∈ incidentEdges (convexHull ℝ s) v, ∃ w ∈ E ∩ polygonVertices (convexHull ℝ s), f v < f w := by
  by_contra! hno
  obtain ⟨w,hw,hh⟩ := h
  apply hh.not_ge (local_max_of_edge_bounds hs hv f ?_ w hw)
  intro E he
  obtain ⟨a,b,_,hab,heq⟩ := affineDim_one_vertices hs he.1
  have ha := hno E he a (heq.symm ▸ mem_insert _ _)
  have hb := hno E he b (heq.symm ▸ mem_insert_of_mem _ (mem_singleton _))
  rw [hab]
  exact (convex_halfSpace_le f.toLinearMap.isLinear (f v)).segment_subset ha hb

end OMA.TenNormals

/-! ## Counting a closed half-plane -/

namespace OMA.TenNormals

open Set
open scoped Classical

variable {s : Set Space}

theorem finite_edges (hs : s.Finite) : (polygonEdges (convexHull ℝ s)).Finite :=
  (finite_exposed hs).subset fun _ h ↦ h.1

theorem finite_vertices (hs : s.Finite) : (polygonVertices (convexHull ℝ s)).Finite :=
  hs.subset extremePoints_convexHull_subset

theorem edge_high_low (hs : s.Finite) (f : StrongDual ℝ Space) (hi : InjOn f (polygonVertices (convexHull ℝ s)))
    {E : Set Space} (he : E ∈ polygonEdges (convexHull ℝ s)) :
    ∃ b ∈ E ∩ polygonVertices (convexHull ℝ s), ∃ a ∈ E ∩ polygonVertices (convexHull ℝ s),
      f a < f b ∧ E ∩ polygonVertices (convexHull ℝ s) = {a,b} ∧ E = segment ℝ a b := by
  obtain ⟨a,b,hab,hE,hep⟩ := affineDim_one_vertices hs he
  have ha := hep.symm ▸ (mem_insert a {b})
  have hb := hep.symm ▸ (mem_insert_of_mem a (mem_singleton b))
  rcases lt_or_gt_of_ne (fun h ↦ hab (hi ha.2 hb.2 h)) with h | h
  · exact ⟨b,hb,a,ha,h,hep,hE⟩
  · exact ⟨a,ha,b,hb,h,hep.trans (pair_comm _ _),hE.trans (segment_symm _ _ _)⟩

/-- Count edges by their higher endpoint. An intermediate vertex has one ascending and one descending edge. -/
theorem polygon_top_fibers (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    (f : StrongDual ℝ Space) (hi : InjOn f (polygonVertices (convexHull ℝ s))) :
    ∃ top : Set Space → Space,
      (∀ E ∈ polygonEdges (convexHull ℝ s), ∃ a ∈ E ∩ polygonVertices (convexHull ℝ s),
        top E ∈ E ∩ polygonVertices (convexHull ℝ s) ∧ f a < f (top E) ∧
        E ∩ polygonVertices (convexHull ℝ s) = {a,top E} ∧ E = segment ℝ a (top E)) ∧
      ∀ v ∈ polygonVertices (convexHull ℝ s),
        {E ∈ polygonEdges (convexHull ℝ s) | top E = v}.ncard =
          if ∀ w ∈ polygonVertices (convexHull ℝ s), f v ≤ f w then 0
          else if ∀ w ∈ polygonVertices (convexHull ℝ s), f w ≤ f v then 2 else 1 := by
  let P := convexHull ℝ s
  let V := polygonVertices P
  let edges := polygonEdges P
  let top (E : Set Space) := if he : E ∈ edges then (edge_high_low hs f hi he).choose else 0
  have spec (E : Set Space) (he : E ∈ edges) :
      ∃ a ∈ E ∩ V, top E ∈ E ∩ V ∧ f a < f (top E) ∧ E ∩ V = {a,top E} ∧ E = segment ℝ a (top E) := by
    obtain ⟨hb,a,ha,hlt,heq,hseg⟩ := (edge_high_low hs f hi he).choose_spec
    exact ⟨a,ha,by simpa [top,he] using hb,by simpa [top,he] using hlt,
      by simpa [top,he] using heq,by simpa [top,he] using hseg⟩
  refine ⟨top,spec,fun v hv ↦ ?_⟩
  let D := {E ∈ edges | top E = v}
  let I := incidentEdges P v
  have sub : D ⊆ I := by
    rintro E ⟨he, ht⟩
    obtain ⟨_,_,hb,_⟩ := spec E he
    exact ⟨he,ht ▸ hb.1⟩
  have hI : I.Finite := (finite_edges hs).subset fun _ h ↦ h.1
  have hcard := polygon_vertex_degree_two hs hd hv
  change I.ncard = 2 at hcard
  by_cases hmin : ∀ w ∈ V, f v ≤ f w
  · rw [if_pos hmin]
    apply (ncard_eq_zero (hI.subset sub)).mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro E ⟨he, ht⟩
    obtain ⟨a,ha,_,hlt,_⟩ := spec E he
    exact (hmin a ha.2).not_gt (ht ▸ hlt)
  rw [if_neg hmin]
  by_cases hmax : ∀ w ∈ V, f w ≤ f v
  · rw [if_pos hmax]
    convert hcard using 2
    apply Subset.antisymm sub
    rintro E ⟨he,hvE⟩
    obtain ⟨a,ha,hb,hlt,hep,_⟩ := spec E he
    have hm : v ∈ ({a,top E} : Set Space) := hep ▸ (show v ∈ E ∩ V from ⟨hvE,hv⟩)
    rcases hm with heq | heq
    · exact ((hmax _ hb.2).not_gt (heq.symm ▸ hlt)).elim
    · exact ⟨he,heq.symm⟩
  rw [if_neg hmax]
  push Not at hmin hmax
  obtain ⟨w,hw,hl⟩ := hmin
  obtain ⟨u,hu,hh⟩ := hmax
  obtain ⟨A,hA,x,hx,hxlt⟩ := upward_edge hs hv (-f) ⟨w,extremePoints_subset hw,neg_lt_neg hl⟩
  obtain ⟨B,hB,y,hy,hygt⟩ := upward_edge hs hv f ⟨u,extremePoints_subset hu,hh⟩
  have low : A ∈ D := by
    refine ⟨hA.1,?_⟩
    obtain ⟨a,_,_,hlt,hep,_⟩ := spec A hA.1
    have hxv : f x < f v := neg_lt_neg_iff.mp hxlt
    have hsv := hep ▸ (show v ∈ A ∩ V from ⟨hA.2,hv⟩)
    have hsx := hep ▸ hx
    rcases hsv with h | h
    · rcases hsx with h' | h'
      · exact (hxv.ne (h'.trans h.symm ▸ rfl)).elim
      · change x = top A at h'
        rw [h,h'] at hxv
        exact (hlt.not_gt hxv).elim
    · exact h.symm
  have high : B ∉ D := by
    rintro ⟨he,ht⟩
    obtain ⟨a,_,_,hlt,hep,_⟩ := spec B he
    rcases (hep ▸ hy : y ∈ ({a,top B} : Set Space)) with h | h
    · rw [h,← ht] at hygt
      exact hlt.not_gt hygt
    · change y = top B at h
      rw [h,ht] at hygt
      exact hygt.false
  have hpos := (ncard_pos (hI.subset sub)).mpr ⟨A,low⟩
  have hlt := ncard_lt_ncard (show D ⊂ I from ⟨sub,fun h ↦ high (h hB)⟩) hI
  change D.ncard = 1
  omega



theorem ncard_fiber_sum {α β : Type*} {S : Set α} {T : Set β} (hs : S.Finite) (ht : T.Finite)
    (f : α → β) : {x ∈ S | f x ∈ T}.ncard = ∑ t ∈ ht.toFinset, {x ∈ S | f x = t}.ncard := by
  have hc (p : α → Prop) : {x ∈ S | p x}.ncard = (hs.toFinset.filter p).card := by
    rw [ncard_eq_toFinset_card _ (hs.sep _)]
    congr 1
    ext x
    simp
  simp only [hc]
  simpa using (Finset.sum_card_fiberwise_eq_card_filter hs.toFinset ht.toFinset f).symm

theorem polygon_height_count (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    (A : Set Space) (hA : A ⊆ polygonVertices (convexHull ℝ s)) (hn : A.Nonempty)
    (f : StrongDual ℝ Space) (hi : InjOn f (polygonVertices (convexHull ℝ s)))
    (hcut : ∀ a ∈ A, ∀ b ∈ polygonVertices (convexHull ℝ s), b ∉ A → f a < f b) :
    {E ∈ polygonEdges (convexHull ℝ s) | E ∩ polygonVertices (convexHull ℝ s) ⊆ A}.ncard + 1 =
      A.ncard + (if A = polygonVertices (convexHull ℝ s) then 1 else 0) := by
  let V := polygonVertices (convexHull ℝ s)
  let edges := polygonEdges (convexHull ℝ s)
  have hV := finite_vertices hs
  have hf := hV.subset hA
  obtain ⟨lo,hlo,hmin⟩ := Set.exists_min_image V f hV (hn.mono hA)
  obtain ⟨hiV,hhi,hmax⟩ := Set.exists_max_image V f hV (hn.mono hA)
  have hal : lo ∈ A := by
    by_contra hnlo
    obtain ⟨a,ha⟩ := hn
    exact (hcut a ha lo hlo hnlo).not_ge (hmin a (hA ha))
  have top_in : hiV ∈ A ↔ A = V := by
    refine ⟨fun h ↦ Subset.antisymm hA (fun x hx ↦ ?_), fun e ↦ e.symm ▸ hhi⟩
    by_contra hno
    exact (hcut hiV h x hx hno).not_ge (hmax x hx)
  obtain ⟨top,spec,hfiber⟩ := polygon_top_fibers hs hd f hi
  have hne : lo ≠ hiV := by
    rintro rfl
    have hsub : V.Subsingleton := fun x hx y hy ↦ hi hx hy
      ((le_antisymm (hmax _ hx) (hmin _ hx)).trans (le_antisymm (hmax _ hy) (hmin _ hy)).symm)
    have hsing := hsub.eq_singleton_of_mem hlo
    have hg := (finite_hull_extreme_generators hs).2
    change convexHull ℝ V = _ at hg
    rw [hsing,convexHull_singleton] at hg
    have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := lo))
    rw [← hg,h0] at hd
    contradiction
  have eqset : {E ∈ edges | E ∩ V ⊆ A} = {E ∈ edges | top E ∈ A} := by
    ext E
    apply and_congr_right
    intro he
    obtain ⟨a,ha,ht,hl,hep,_⟩ := spec E he
    refine ⟨fun h ↦ h ht,fun h x hx ↦ ?_⟩
    rcases (hep ▸ hx : x ∈ ({a,top E} : Set Space)) with hxa | hxt
    · by_contra hn
      exact (hcut (top E) h x hx.2 hn).not_ge (hxa.symm ▸ hl.le)
    · exact hxt.symm ▸ h
  change {E ∈ edges | E ∩ V ⊆ A}.ncard + 1 = _
  rw [eqset,ncard_fiber_sum (finite_edges hs) hf top]
  have hpoint (x) (hx : x ∈ A) :
      {E ∈ edges | top E = x}.ncard + (if x = lo then 1 else 0) =
        1 + (if x = hiV then 1 else 0) := by
    have hm : (∀ w ∈ V, f x ≤ f w) ↔ x = lo :=
      ⟨fun h ↦ hi (hA hx) hlo (le_antisymm (h _ hlo) (hmin _ (hA hx))), fun e ↦ e.symm ▸ hmin⟩
    have hM : (∀ w ∈ V, f w ≤ f x) ↔ x = hiV :=
      ⟨fun h ↦ hi (hA hx) hhi (le_antisymm (hmax _ (hA hx)) (h _ hhi)), fun e ↦ e.symm ▸ hmax⟩
    rw [hfiber x (hA hx),hm,hM]
    by_cases h : x = lo <;> by_cases k : x = hiV <;> simp_all
  have hsum := Finset.sum_congr (s₁ := hf.toFinset) rfl (fun x hx ↦ hpoint x (hf.mem_toFinset.mp hx))
  simp only [Finset.sum_add_distrib] at hsum
  simpa [hal,top_in, ncard_eq_toFinset_card A hf] using hsum

def markedVertices {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Set E) (f : StrongDual ℝ E) (c : ℝ) :=
  {v ∈ polygonVertices P | f v ≤ c}

def markedEdges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) (f : StrongDual ℝ E) (c : ℝ) :=
  {E ∈ polygonEdges P | ∀ x ∈ E, f x ≤ c}

theorem polygon_halfplane_count (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    (f : StrongDual ℝ Space) (c : ℝ) (hn : (markedVertices (convexHull ℝ s) f c).Nonempty) :
    (markedEdges (convexHull ℝ s) f c).ncard + 1 =
      (markedVertices (convexHull ℝ s) f c).ncard +
        (if markedVertices (convexHull ℝ s) f c = polygonVertices (convexHull ℝ s) then 1 else 0) := by
  let P := convexHull ℝ s
  let V := polygonVertices P
  let A := markedVertices P f c
  obtain ⟨g,hi,hg⟩ := refine_vertex_height (finite_vertices hs) f
  have hcut : ∀ a ∈ A, ∀ b ∈ V, b ∉ A → g a < g b := by
    intro a ha b hb hn
    exact hg a ha.1 b hb (lt_of_le_of_lt ha.2 (lt_of_not_ge fun h ↦ hn ⟨hb,h⟩))
  have heq : markedEdges P f c = {E ∈ polygonEdges P | E ∩ V ⊆ A} := by
    ext E
    apply and_congr_right
    intro he
    refine ⟨fun h x hx ↦ ⟨hx.2,h _ hx.1⟩,fun h ↦ ?_⟩
    obtain ⟨a,b,_,hseg,hep⟩ := affineDim_one_vertices hs he
    have ha := (h (hep.symm ▸ mem_insert _ _)).2
    have hb := (h (hep.symm ▸ mem_insert_of_mem _ (mem_singleton _))).2
    rw [hseg]
    exact (convex_halfSpace_le f.toLinearMap.isLinear c).segment_subset ha hb
  exact heq.symm ▸ polygon_height_count hs hd A (fun _ h ↦ h.1) hn g hi hcut

theorem polygon_halfplane_block (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    (f : StrongDual ℝ Space) (c : ℝ) (hn : (markedVertices (convexHull ℝ s) f c).Nonempty)
    (hu : ∃ v ∈ polygonVertices (convexHull ℝ s), c < f v) :
    (markedVertices (convexHull ℝ s) f c).ncard = (markedEdges (convexHull ℝ s) f c).ncard + 1 := by
  obtain ⟨v,hv,hl⟩ := hu
  have hne : markedVertices (convexHull ℝ s) f c ≠ polygonVertices (convexHull ℝ s) :=
    fun e ↦ hl.not_ge (show v ∈ markedVertices (convexHull ℝ s) f c from e.symm ▸ hv).2
  simpa [hne] using (polygon_halfplane_count hs hd f c hn).symm

end OMA.TenNormals

/-! ## The boundary cycle -/

namespace OMA.TenNormals

open Set
open scoped Classical

variable {s : Set Space}

theorem vertices_nonempty_of_dim_pos (hs : s.Finite) (hd : 0 < affineDim (convexHull ℝ s)) :
    (polygonVertices (convexHull ℝ s)).Nonempty := by
  by_contra! h
  have he := (finite_hull_extreme_generators hs).2
  change convexHull ℝ (polygonVertices (convexHull ℝ s)) = _ at he
  rw [h,convexHull_empty] at he
  have hz := affineDim_eq_zero_iff.mpr (subsingleton_empty : (∅ : Set Space).Subsingleton)
  rw [← he,hz] at hd
  contradiction

theorem polygon_edges_eq_vertices (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2) :
    (polygonEdges (convexHull ℝ s)).ncard = (polygonVertices (convexHull ℝ s)).ncard := by
  let P := convexHull ℝ s
  have hv : markedVertices P 0 0 = polygonVertices P := by ext; simp [markedVertices]
  have he : markedEdges P 0 0 = polygonEdges P := by ext; simp [markedEdges]
  have h := polygon_halfplane_count hs hd 0 0 (hv.symm ▸ vertices_nonempty_of_dim_pos hs (by omega))
  change (markedEdges P 0 0).ncard + 1 = (markedVertices P 0 0).ncard + (if markedVertices P 0 0 = polygonVertices P then 1 else 0) at h
  simpa only [hv,he,if_true,add_left_inj] using h

theorem polygon_halfplane_empty {f : StrongDual ℝ Space} {c : ℝ} (hs : s.Finite)
    (h : markedVertices (convexHull ℝ s) f c = ∅) : markedEdges (convexHull ℝ s) f c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro E he
  obtain ⟨a,b,_,_,hp⟩ := affineDim_one_vertices hs he.1
  have ha := hp.symm ▸ mem_insert a {b}
  exact (h ▸ (show a ∈ markedVertices _ f c from ⟨ha.2,he.2 a ha.1⟩) : a ∈ (∅ : Set Space))

def boundaryAdjacent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) (v w : E) : Prop :=
  v ∈ polygonVertices P ∧ w ∈ polygonVertices P ∧ v ≠ w ∧ ∃ E ∈ polygonEdges P, v ∈ E ∧ w ∈ E

theorem polygon_boundary_connected (hs : s.Finite) {a b : Space}
    (ha : a ∈ polygonVertices (convexHull ℝ s)) (hb : b ∈ polygonVertices (convexHull ℝ s)) :
    Relation.ReflTransGen (boundaryAdjacent (convexHull ℝ s)) a b := by
  let P := convexHull ℝ s
  let T := {v ∈ polygonVertices P | ¬ Relation.ReflTransGen (boundaryAdjacent P) a v}
  by_contra hn
  have hfin : T.Finite := (finite_vertices hs).sep _
  obtain ⟨f,h⟩ := (finite_vertex_iff_exposed hs).mp ha (singleton_nonempty a)
  change ({a} : Set Space) = f.toExposed P at h
  have hm := (h ▸ mem_singleton a : a ∈ f.toExposed _).2
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image T f hfin ⟨b,hb,hn⟩
  have hvP : v ∈ P := extremePoints_subset hv.1
  have hlt : f v < f a := lt_of_le_of_ne (hm v hvP) (fun he ↦ by
    have hg : v ∈ f.toExposed P := ⟨hvP,fun x hx ↦ (hm x hx).trans he.ge⟩
    have hva : v = a := mem_singleton_iff.mp (h.symm ▸ hg)
    exact hv.2 (hva.symm ▸ Relation.ReflTransGen.refl))
  obtain ⟨E,hE,w,hw,hgt⟩ := upward_edge hs hv.1 f ⟨a,extremePoints_subset ha,hlt⟩
  have hpath : Relation.ReflTransGen (boundaryAdjacent P) a w := by
    by_contra hno
    exact hgt.not_ge (hmax w ⟨hw.2,hno⟩)
  exact hv.2 (hpath.tail ⟨hw.2,hv.1,fun e ↦ hgt.ne (congrArg f e.symm),E,hE.1,hw.1,hE.2⟩)

theorem polygon_three_vertices (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2) :
    3 ≤ (polygonVertices (convexHull ℝ s)).ncard := by
  let V := polygonVertices (convexHull ℝ s)
  have gen : convexHull ℝ V = convexHull ℝ s := (finite_hull_extreme_generators hs).2
  have hdim : Module.finrank ℝ (vectorSpan ℝ V) = 2 := by
    rw [←gen] at hd
    unfold affineDim at hd
    rwa [affineSpan_convexHull,direction_affineSpan] at hd
  let := (finite_vertices hs).fintype
  let := (vertices_nonempty_of_dim_pos hs (by omega)).to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ (fun x : V ↦ x.val)
  rw [Subtype.range_coe,hdim] at h
  change 3 ≤ Nat.card V
  rwa [Nat.card_eq_fintype_card]

end OMA.TenNormals

/-! ## Polygons in an arbitrary Euclidean plane -/

namespace OMA.TenNormals

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem plane_embedding (hd : Module.finrank ℝ E = 2) :
    ∃ (e : E →L[ℝ] Space) (p : Space →L[ℝ] E), Function.LeftInverse p e := by
  let a : (E × ℝ) ≃ₗ[ℝ] Space := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod,hd])
  let A := a.toContinuousLinearEquiv
  exact ⟨A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ),
    (ContinuousLinearMap.fst ℝ E ℝ).comp A.symm.toContinuousLinearMap,fun x ↦ by simp [A]⟩

omit [FiniteDimensional ℝ E] in
theorem affineDim_linear_image (e : E →L[ℝ] Space) (hi : Function.Injective e) (P : Set E) :
    affineDim (e '' P) = affineDim P := by
  unfold affineDim
  rw [direction_affineSpan,direction_affineSpan]
  have h := e.toLinearMap.toAffineMap.map_vectorSpan (s := P)
  change Submodule.map e.toLinearMap (vectorSpan ℝ P) = vectorSpan ℝ (e '' P) at h
  rw [← h]
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

omit [FiniteDimensional ℝ E] in
private theorem map_exposed_iff (e : E →L[ℝ] Space) (p : Space →L[ℝ] E)
    (hi : Function.LeftInverse p e) (P F : Set E) :
    IsExposed ℝ (e '' P) (e '' F) ↔ IsExposed ℝ P F := by
  have hpe (x : E) : p (e x) = x := hi x
  constructor
  · intro h hn
    obtain ⟨g,hg⟩ := h (hn.image e)
    refine ⟨g.comp e,Set.ext fun x ↦ ?_⟩
    change e '' F = g.toExposed (e '' P) at hg
    have hh := Set.ext_iff.mp hg (e x)
    simpa only [hi.injective.mem_set_image,ContinuousLinearMap.toExposed,mem_ofPred_eq,
      forall_mem_image,ContinuousLinearMap.comp_apply] using hh
  · intro h hn
    obtain ⟨g,hg⟩ := h (image_nonempty.mp hn)
    change F = g.toExposed P at hg
    refine ⟨g.comp p,Set.ext fun y ↦ ?_⟩
    change y ∈ e '' F ↔ y ∈ e '' P ∧ ∀ z ∈ e '' P, g (p z) ≤ g (p y)
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh := (hg ▸ hx : x ∈ g.toExposed P)
      exact ⟨mem_image_of_mem _ hh.1,by simpa only [forall_mem_image,hpe] using hh.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hh⟩
      exact ⟨x,hg.symm ▸ ⟨hx,by simpa only [forall_mem_image,hpe] using hh⟩,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem polygonVertices_linear_image (e : E →L[ℝ] Space) (hi : Function.Injective e) (P : Set E) :
    polygonVertices (e '' P) = e '' polygonVertices P := by
  have seg (x a b : E) : e x ∈ segment ℝ (e a) (e b) ↔ x ∈ segment ℝ a b := by
    have h := image_segment ℝ e.toLinearMap.toAffineMap a b
    change e '' segment ℝ a b = segment ℝ (e a) (e b) at h
    rw [←h,hi.mem_set_image]
  have pt (x : E) : e x ∈ polygonVertices (e '' P) ↔ x ∈ polygonVertices P := by
    simp only [polygonVertices,mem_extremePoints_iff_forall_segment,hi.mem_set_image,
      forall_mem_image,seg,hi.eq_iff]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,_,rfl⟩ := extremePoints_subset hz
    exact ⟨x,(pt x).mp hz,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (pt x).mpr hx

theorem polygonEdges_linear_image (e : E →L[ℝ] Space) (p : Space →L[ℝ] E)
    (hi : Function.LeftInverse p e) (P : Set E) :
    polygonEdges (e '' P) = Set.image e '' polygonEdges P := by
  apply Subset.antisymm
  · rintro F ⟨hF,hd⟩
    have he := image_preimage_eq_of_subset (hF.subset.trans (image_subset_range _ _))
    exact ⟨e ⁻¹' F,⟨(map_exposed_iff e p hi P _).mp (he.symm ▸ hF),
      (affineDim_linear_image e hi.injective _).symm.trans ((congrArg affineDim he).trans hd)⟩,he⟩
  · rintro _ ⟨F,⟨hF,hd⟩,rfl⟩
    exact ⟨(map_exposed_iff e p hi P F).mpr hF,(affineDim_linear_image e hi.injective _).trans hd⟩

private theorem marks_image (e : E →L[ℝ] Space) (p : Space →L[ℝ] E)
    (hi : Function.LeftInverse p e) (P : Set E) (f : StrongDual ℝ E) (c : ℝ) :
    markedVertices (e '' P) (f.comp p) c = e '' markedVertices P f c ∧
    markedEdges (e '' P) (f.comp p) c = Set.image e '' markedEdges P f c := by
  have hpe (x : E) : p (e x) = x := hi x
  constructor
  · ext z
    constructor
    · rintro ⟨hz,hle⟩
      obtain ⟨x,hx,rfl⟩ := polygonVertices_linear_image e hi.injective P ▸ hz
      exact ⟨x,⟨hx,by simpa only [ContinuousLinearMap.comp_apply,hpe] using hle⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(polygonVertices_linear_image e hi.injective P).symm ▸ mem_image_of_mem _ hx.1,
        by simpa only [ContinuousLinearMap.comp_apply,hpe] using hx.2⟩
  · ext F
    constructor
    · rintro ⟨hF,hle⟩
      obtain ⟨G,hG,rfl⟩ := polygonEdges_linear_image e p hi P ▸ hF
      exact ⟨G,⟨hG,by simpa only [forall_mem_image,ContinuousLinearMap.comp_apply,hpe] using hle⟩,rfl⟩
    · rintro ⟨G,hG,rfl⟩
      exact ⟨(polygonEdges_linear_image e p hi P).symm ▸ mem_image_of_mem _ hG.1,
        by simpa only [forall_mem_image,ContinuousLinearMap.comp_apply,hpe] using hG.2⟩

theorem plane_polygon_halfplane_block (hplane : Module.finrank ℝ E = 2) {s : Set E}
    (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty) (f : StrongDual ℝ E) (c : ℝ)
    (hmark : (markedVertices (convexHull ℝ s) f c).Nonempty)
    (habove : ∃ v ∈ polygonVertices (convexHull ℝ s), c < f v) :
    (markedVertices (convexHull ℝ s) f c).ncard = (markedEdges (convexHull ℝ s) f c).ncard + 1 := by
  obtain ⟨e,p,hi⟩ := plane_embedding hplane
  have hpe (x : E) : p (e x) = x := hi x
  let P := convexHull ℝ s
  have himg : e '' P = convexHull ℝ (e '' s) := e.toLinearMap.image_convexHull s
  have hd : affineDim P = 2 := by
    unfold P affineDim
    rw [affineSpan_convexHull,affineSpan_eq_top_of_nonempty_interior hn,
      AffineSubspace.direction_top,finrank_top,hplane]
  obtain ⟨hV,hE⟩ := marks_image e p hi P f c
  obtain ⟨v,hv,hlt⟩ := habove
  have hu : ∃ w ∈ polygonVertices (e '' P), c < f.comp p w :=
    ⟨e v,(polygonVertices_linear_image e hi.injective P).symm ▸ mem_image_of_mem _ hv,by simpa only [ContinuousLinearMap.comp_apply,hpe] using hlt⟩
  have h := polygon_halfplane_block (hs.image e) (himg ▸ (affineDim_linear_image e hi.injective P).trans hd)
    (f.comp p) c (himg ▸ hV.symm ▸ hmark.image e) (himg ▸ hu)
  rwa [←himg,hV,hE,ncard_image_of_injective _ hi.injective,ncard_image_of_injective _ hi.injective.image_injective] at h

end OMA.TenNormals

/-! ## A single spanning boundary cycle -/

namespace OMA.TenNormals

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure PolygonBoundary (P : Set E) : Prop where
  finite_vertices : (polygonVertices P).Finite
  three_vertices : 3 ≤ (polygonVertices P).ncard
  edge_count : (polygonEdges P).ncard = (polygonVertices P).ncard
  endpoints : ∀ F ∈ polygonEdges P, ∃ a b, a ≠ b ∧ F = segment ℝ a b ∧ F ∩ polygonVertices P = {a,b}
  degree_two : ∀ v ∈ polygonVertices P, (incidentEdges P v).ncard = 2
  connected : ∀ a ∈ polygonVertices P, ∀ b ∈ polygonVertices P, Relation.ReflTransGen (boundaryAdjacent P) a b

theorem embedded_polygon_boundary {s : Set Space} (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2) :
    PolygonBoundary (convexHull ℝ s) :=
  ⟨finite_vertices hs,polygon_three_vertices hs hd,polygon_edges_eq_vertices hs hd,
    fun _ he ↦ affineDim_one_vertices hs he,fun _ hv ↦ polygon_vertex_degree_two hs hd hv,
    fun _ ha _ hb ↦ polygon_boundary_connected hs ha hb⟩

def boundaryGraph (P : Set E) : SimpleGraph (polygonVertices P) where
  Adj v w := boundaryAdjacent P v.val w.val
  symm := by
    constructor
    rintro v w ⟨hv,hw,hne,F,hF,hvF,hwF⟩
    exact ⟨hw,hv,hne.symm,F,hF,hwF,hvF⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

theorem PolygonBoundary.spanning_cycle {P : Set E} (h : PolygonBoundary P) :
    ∃ (v : polygonVertices P) (p : (boundaryGraph P).Walk v v), p.IsCycle ∧ p.toSubgraph.verts = univ := by
  let G := boundaryGraph P
  let V := polygonVertices P
  let := h.finite_vertices.fintype
  have hn := (ncard_pos h.finite_vertices).mp (by have := h.three_vertices; omega)
  obtain ⟨x,hx⟩ := hn
  let v : V := ⟨x,hx⟩
  have edges (F : Set E) (hF : F ∈ polygonEdges P) {a b : E} (ha : a ∈ F ∩ V) (hb : b ∈ F ∩ V)
      (hab : a ≠ b) : F = segment ℝ a b ∧ F ∩ V = {a,b} := by
    obtain ⟨u,w,_,hs,he⟩ := h.endpoints F hF
    rcases (he ▸ ha : a ∈ ({u,w} : Set E)) with e | e <;> rcases (he ▸ hb : b ∈ ({u,w} : Set E)) with g | g
    · exact (hab (e.trans g.symm)).elim
    · change b = w at g
      simpa only [e,g] using And.intro hs he
    · change a = w at e
      exact ⟨by rw [e,g,segment_symm]; exact hs,by rw [e,g,pair_comm]; exact he⟩
    · change a = w at e
      change b = w at g
      exact (hab (e.trans g.symm)).elim
  have ncard (a : V) : (G.neighborSet a).ncard = 2 := by
    rw [← h.degree_two a.val a.property]
    apply ncard_congr (fun w _ ↦ segment ℝ a.val w.val)
    · intro w hw
      obtain ⟨_,_,hne,F,hF,ha,hb⟩ := hw
      have he := (edges F hF ⟨ha,a.property⟩ ⟨hb,w.property⟩ hne).1
      exact he ▸ (show F ∈ incidentEdges P a.val from ⟨hF,ha⟩)
    · intro w u hw hu heq
      obtain ⟨_,_,hne,F,hF,ha,hb⟩ := hw
      obtain ⟨_,_,hn',J,hJ,haj,hc⟩ := hu
      obtain ⟨he,hp⟩ := edges F hF ⟨ha,a.property⟩ ⟨hb,w.property⟩ hne
      have hj := (edges J hJ ⟨haj,a.property⟩ ⟨hc,u.property⟩ hn').1
      have hwj : u.val ∈ F := (he.trans (heq.trans hj.symm)).symm ▸ hc
      rcases (hp ▸ (show u.val ∈ F ∩ V from ⟨hwj,u.property⟩) : u.val ∈ ({a.val,w.val} : Set E)) with hu | hu
      · exact (hn' hu.symm).elim
      · exact Subtype.ext (mem_singleton_iff.mp hu).symm
    · rintro F ⟨hF,ha⟩
      obtain ⟨u,w,hne,hs,he⟩ := h.endpoints F hF
      have hu := he.symm ▸ mem_insert u {w}
      have hw := he.symm ▸ mem_insert_of_mem u (mem_singleton w)
      rcases (he ▸ (show a.val ∈ F ∩ V from ⟨ha,a.property⟩) : a.val ∈ ({u,w} : Set E)) with e | e
      · exact ⟨⟨w,hw.2⟩,⟨a.property,hw.2,e.symm ▸ hne,F,hF,ha,hw.1⟩,e.symm ▸ hs.symm⟩
      · change a.val = w at e
        exact ⟨⟨u,hu.2⟩,⟨a.property,hu.2,e.symm ▸ hne.symm,F,hF,ha,hu.1⟩,e.symm ▸ (segment_symm ℝ w u).trans hs.symm⟩
  have hcycles : G.IsCycles := fun {w} _ ↦ ncard w
  have hreach (a b : V) : G.Reachable a b := by
    let pick (z : E) : V := if hz : z ∈ V then ⟨z,hz⟩ else a
    have hu (z : E) (hz : z ∈ V) : (pick z).val = z := by simp [pick,hz]
    have rel (z t : E) (hz : boundaryAdjacent P z t) : G.Adj (pick z) (pick t) := by
      change boundaryAdjacent P (pick z).val (pick t).val
      rwa [hu z hz.1,hu t hz.2.1]
    have path := Relation.ReflTransGen.lift pick rel a.val b.val (h.connected _ a.property _ b.property)
    change Relation.ReflTransGen G.Adj (pick a.val) (pick b.val) at path
    exact (G.reachable_iff_reflTransGen a b).mpr (by simpa [pick,a.property,b.property] using path)
  have hc : (G.connectedComponentMk v).supp = univ := eq_univ_of_forall (fun a ↦
    (G.connectedComponentMk v).mem_supp_iff a |>.mpr (SimpleGraph.ConnectedComponent.sound (hreach a v)))
  have hnn := nonempty_of_ncard_ne_zero (show (G.neighborSet v).ncard ≠ 0 by rw [ncard]; decide)
  obtain ⟨p,hp,he⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show v ∈ (G.connectedComponentMk v).supp from rfl) hnn
  exact ⟨v,p,hp,he.trans hc⟩



theorem plane_polygon_boundary (hplane : Module.finrank ℝ E = 2) {s : Set E} (hs : s.Finite)
    (hn : (interior (convexHull ℝ s)).Nonempty) : PolygonBoundary (convexHull ℝ s) := by
  obtain ⟨e,p,hi⟩ := plane_embedding hplane
  let P := convexHull ℝ s
  let Q := e '' P
  have himg : Q = convexHull ℝ (e '' s) := e.toLinearMap.image_convexHull s
  have hd : affineDim P = 2 := by
    unfold P affineDim
    rw [affineSpan_convexHull,affineSpan_eq_top_of_nonempty_interior hn,AffineSubspace.direction_top,finrank_top,hplane]
  have hB : PolygonBoundary Q := himg.symm ▸ embedded_polygon_boundary (hs.image e)
    (himg ▸ (affineDim_linear_image e hi.injective P).trans hd)
  have he : polygonEdges Q = Set.image e '' polygonEdges P := polygonEdges_linear_image e p hi P
  have hv : polygonVertices Q = e '' polygonVertices P := polygonVertices_linear_image e hi.injective P
  have cardV : (polygonVertices Q).ncard = (polygonVertices P).ncard := hv ▸ ncard_image_of_injective _ hi.injective
  have cardE : (polygonEdges Q).ncard = (polygonEdges P).ncard := he ▸ ncard_image_of_injective _ hi.injective.image_injective
  have hpe (x : E) : p (e x) = x := hi x
  refine ⟨hs.subset extremePoints_convexHull_subset,cardV ▸ hB.three_vertices,cardE.symm.trans (hB.edge_count.trans cardV),?_,?_,?_⟩
  · intro F hF
    obtain ⟨a,b,hab,hseg,hpair⟩ := hB.endpoints _ (he.symm ▸ mem_image_of_mem _ hF)
    have ha := hpair.symm ▸ mem_insert a {b}
    have hb := hpair.symm ▸ mem_insert_of_mem a (mem_singleton b)
    obtain ⟨u,_,rfl⟩ := ha.1
    obtain ⟨w,_,rfl⟩ := hb.1
    refine ⟨u,w,fun h ↦ hab (congrArg e h),hi.injective.image_injective ?_,hi.injective.image_injective ?_⟩
    · exact hseg.trans (image_segment ℝ e.toLinearMap.toAffineMap u w).symm
    · rw [image_inter hi.injective,← hv,hpair,image_pair]
  · intro v hvin
    have hu := hB.degree_two (e v) (hv.symm ▸ mem_image_of_mem _ hvin)
    have hf : incidentEdges Q (e v) = Set.image e '' incidentEdges P v := by
      ext F
      constructor
      · rintro ⟨hF,hvF⟩
        obtain ⟨D,hD,rfl⟩ := he ▸ hF
        exact ⟨D,⟨hD,hi.injective.mem_set_image.mp hvF⟩,rfl⟩
      · rintro ⟨D,⟨hD,hvD⟩,rfl⟩
        exact ⟨he.symm ▸ mem_image_of_mem _ hD,mem_image_of_mem _ hvD⟩
    rwa [hf,ncard_image_of_injective _ hi.injective.image_injective] at hu
  · intro u hu v hvin
    have path := hB.connected (e u) (hv.symm ▸ mem_image_of_mem _ hu) (e v) (hv.symm ▸ mem_image_of_mem _ hvin)
    have rel (z t : Space) (h : boundaryAdjacent Q z t) : boundaryAdjacent P (p z) (p t) := by
      obtain ⟨hz,ht,hne,F,hF,hzF,htF⟩ := h
      obtain ⟨a,ha,rfl⟩ := hv ▸ hz
      obtain ⟨b,hb,rfl⟩ := hv ▸ ht
      obtain ⟨D,hD,rfl⟩ := he ▸ hF
      rw [hpe,hpe]
      exact ⟨ha,hb,fun h ↦ hne (congrArg e h),D,hD,hi.injective.mem_set_image.mp hzF,hi.injective.mem_set_image.mp htF⟩
    have path' : Relation.ReflTransGen (boundaryAdjacent P) (p (e u)) (p (e v)) := Relation.ReflTransGen.lift p rel (e u) (e v) path
    simpa only [hpe] using path'

theorem PolygonBoundary.all_marked {P : Set E} (h : PolygonBoundary P) (f : StrongDual ℝ E) (c : ℝ)
    (hm : ∀ v ∈ polygonVertices P, f v ≤ c) :
    (1 : ℤ) - (markedVertices P f c).ncard + (markedEdges P f c).ncard = 1 := by
  have hV : markedVertices P f c = polygonVertices P :=
    Subset.antisymm (fun _ hx ↦ hx.1) (fun x hx ↦ ⟨hx,hm x hx⟩)
  have hE : markedEdges P f c = polygonEdges P := by
    refine Subset.antisymm (fun _ hx ↦ hx.1) (fun F hF ↦ ⟨hF,?_⟩)
    obtain ⟨a,b,_,hseg,hep⟩ := h.endpoints F hF
    have ha := hm _ (hep.symm ▸ mem_insert a {b}).2
    have hb := hm _ (hep.symm ▸ mem_insert_of_mem a (mem_singleton b)).2
    rw [hseg]
    exact (convex_halfSpace_le f.toLinearMap.isLinear c).segment_subset ha hb
  rw [hV,hE,h.edge_count]
  ring

theorem PolygonBoundary.none_marked {P : Set E} (h : PolygonBoundary P) (f : StrongDual ℝ E) (c : ℝ)
    (hm : ∀ v ∈ polygonVertices P, c < f v) :
    (1 : ℤ) - (markedVertices P f c).ncard + (markedEdges P f c).ncard = 1 := by
  have hV : markedVertices P f c = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ (hm x hx.1).not_ge hx.2
  have hE : markedEdges P f c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨a,b,_,_,hp⟩ := h.endpoints F hF.1
    have ha := hp.symm ▸ mem_insert a {b}
    exact (hm a ha.2).not_ge (hF.2 a ha.1)
  simp [hV,hE]

end OMA.TenNormals

namespace OMA.TenNormals

open Set

/-- At each relative boundary point of a convex set there is a proper exposed subface. -/
theorem relative_boundary_support {F : Set Space} (hc : Convex ℝ F) {z : Space}
    (hz : z ∈ F) (hb : z ∉ intrinsicInterior ℝ F) :
    ∃ G, IsExposed ℝ F G ∧ z ∈ G ∧ G ≠ F := by
  let A := affineSpan ℝ F
  let zA : A := ⟨z, subset_affineSpan ℝ F hz⟩
  let : Nonempty A := ⟨zA⟩
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ zA
  let S : Set A := (↑) ⁻¹' F
  let T : Set A.direction := e ⁻¹' S
  have ezero : e 0 = zA := by simp [e]
  have pre : interior T = e ⁻¹' interior S := (e.toHomeomorph.preimage_interior S).symm
  have h₀ : (0 : A.direction) ∉ interior T := by
    rw [pre]
    intro h
    exact hb ⟨zA, ezero ▸ h, rfl⟩
  have hn : (interior T).Nonempty := by
    obtain ⟨_, ⟨p, hp, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hc ⟨z, hz⟩
    rw [pre]
    exact ⟨e.symm p, by simpa using hp⟩
  have ht : Convex ℝ T := by
    let a : A.direction →ᵃ[ℝ] Space := A.subtype.comp e.toAffineMap
    exact hc.affine_preimage a
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point ht h₀ hn
  let l := f.comp A.direction.orthogonalProjectionOnto
  have eval (v : A.direction) : l ((e v : A) : Space) = f v + l z := by
    change l ((v : Space) + z) = _
    rw [map_add]
    simp [l]
  have hglobal : ∀ w ∈ F, l w ≤ l z := by
    intro w hw
    let p : A := ⟨w, subset_affineSpan ℝ F hw⟩
    have hm := hmax (e.symm p) (by change ((e (e.symm p) : A) : Space) ∈ F; simpa using hw)
    have h := eval (e.symm p)
    rw [e.apply_symm_apply] at h
    change l w = _ at h
    rw [h]
    simpa using hm
  let G := l.toExposed F
  have hzG : z ∈ G := ⟨hz, hglobal⟩
  refine ⟨G, ContinuousLinearMap.toExposed.isExposed, hzG, fun he ↦ hf ?_⟩
  have hconstant : EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ Space (l z)) F := by
    intro w hw
    have hwG : w ∈ G := he ▸ hw
    exact le_antisymm (hglobal _ hw) (hwG.2 _ hz)
  have hcA := AffineMap.eqOn_affineSpan hconstant
  ext v
  have h := hcA (e v).property
  change l ((e v : A) : Space) = l z at h
  rw [eval] at h
  simpa using h

theorem mem_intrinsicInterior_leastFace {s : Set Space} (hs : s.Finite) {z : Space}
    (hz : z ∈ convexHull ℝ s) :
    z ∈ intrinsicInterior ℝ (leastFace (convexHull ℝ s) z) := by
  by_contra hb
  have hexp := leastFace_exposed hs hz
  obtain ⟨G, hG, hzG, hne⟩ := relative_boundary_support
    (hexp.convex (convex_convexHull ℝ _)) (mem_leastFace _ _) hb
  exact hne (Subset.antisymm hG.subset (leastFace_subset (exposed_trans_finite hs hexp hG) hzG))

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Pointwise

/-- Slice a cone of generators by a strictly positive linear functional.
The slice is the finite planar hull of the normalized generators when the input is finite. -/
theorem cone_slice {s : Set Space} (l : StrongDual ℝ Space) (hpos : ∀ x ∈ s, 0 < l x) :
    {x ∈ ConvexCone.hull ℝ s | l x = 1} =
    convexHull ℝ ((fun x ↦ (l x)⁻¹ • x) '' s) := by
  let S := (fun x ↦ (l x)⁻¹ • x) '' s
  let H := convexHull ℝ S
  let C := ConvexCone.hull ℝ s
  have hc : Convex ℝ H := convex_convexHull _ _
  have normed : ∀ u ∈ S, l u = 1 := by
    rintro u ⟨x, hx, rfl⟩
    simp [map_smul, (hpos x hx).ne']
  have level : H ⊆ {u | l u = 1} := by
    refine convexHull_min normed ?_
    intro u hu v hv a b _ _ hab
    change l (a • u + b • v) = 1
    change l u = 1 at hu
    change l v = 1 at hv
    simpa [map_add, map_smul, hu, hv] using hab
  have inside : H ⊆ C := by
    apply convexHull_min _ C.convex
    rintro u ⟨x, hx, rfl⟩
    exact C.smul_mem (inv_pos.mpr (hpos _ hx)) (ConvexCone.subset_hull hx)
  have gen : C ≤ ConvexCone.hull ℝ H := by
    apply ConvexCone.hull_min
    intro x hx
    have hu : (l x)⁻¹ • x ∈ H := subset_convexHull ℝ S ⟨x, hx, rfl⟩
    have := (ConvexCone.hull ℝ H).smul_mem (hpos x hx) (ConvexCone.subset_hull hu)
    simpa [smul_smul, (hpos x hx).ne'] using this
  refine Subset.antisymm ?_ (fun u hu ↦ ⟨inside hu, level hu⟩)
  rintro x ⟨hx, hx1⟩
  obtain ⟨r, _, u, hu, rfl⟩ := (ConvexCone.mem_hull_of_convex hc).mp (gen hx)
  have hu1 : l u = 1 := level hu
  have hr : r = 1 := by simpa [map_smul, hu1] using hx1
  simpa [hr] using hu

end OMA.TenNormals

namespace OMA.TenNormals

open scoped RealInnerProductSpace Topology
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure ClosedFaceData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  convex : Convex ℝ carrier

namespace ClosedFaceData

variable (H : ClosedFaceData E)

private theorem exists_foot (y : E) :
    ∃ z ∈ H.carrier, ∀ w ∈ H.carrier, ⟪y - z, w - z⟫ ≤ 0 := by
  obtain ⟨z, hz, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex H.nonempty H.closed.isComplete H.convex y
  exact ⟨z, hz, (norm_eq_iInf_iff_real_inner_le_zero H.convex hz).mp hmin⟩

noncomputable def foot (y : E) : E := (H.exists_foot y).choose

theorem foot_mem (y : E) : H.foot y ∈ H.carrier := (H.exists_foot y).choose_spec.1

theorem foot_inequality (y : E) {w : E} (hw : w ∈ H.carrier) :
    ⟪y - H.foot y, w - H.foot y⟫ ≤ 0 := (H.exists_foot y).choose_spec.2 w hw

omit [CompleteSpace E] in
private theorem contraction_bound {y y' p q : E}
    (hp : ⟪y - p, q - p⟫ ≤ 0) (hq : ⟪y' - q, p - q⟫ ≤ 0) :
    ‖p - q‖ ≤ ‖y - y'‖ := by
  have heq : y - y' = (y - p) + (p - q) - (y' - q) := by abel
  have hrev : q - p = -(p - q) := by abel
  rw [hrev, inner_neg_right] at hp
  have hcs := real_inner_le_norm (y - y') (p - q)
  conv_lhs at hcs => rw [heq, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg _) h)]

theorem foot_eq_iff {y p : E} :
    H.foot y = p ↔ p ∈ H.carrier ∧ ∀ w ∈ H.carrier, ⟪y - p, w - p⟫ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨H.foot_mem _, fun _ hw ↦ H.foot_inequality _ hw⟩
  · rintro ⟨hp, h⟩
    have := contraction_bound (H.foot_inequality y hp) (h _ (H.foot_mem y))
    exact sub_eq_zero.mp (by simpa using this)

theorem foot_lipschitz : LipschitzWith 1 H.foot := by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  simpa [dist_eq_norm] using
    contraction_bound (H.foot_inequality y (H.foot_mem y')) (H.foot_inequality y' (H.foot_mem y))

theorem foot_continuous : Continuous H.foot := H.foot_lipschitz.continuous

end ClosedFaceData

def strictNormal (P : Set Space) (y z : Space) : Prop :=
  Normal P y z ∧ leastFace P z = (innerSL ℝ (z - y)).toExposed P

private theorem exposed_at_support {P : Set Space} {y z : Space} (hz : z ∈ P)
    (h : ∀ w ∈ P, ⟪y - z, w - z⟫ ≤ 0) :
    z ∈ (innerSL ℝ (y - z)).toExposed P := by
  refine ⟨hz, fun w hw ↦ ?_⟩
  have := h w hw
  rwa [inner_sub_right, sub_nonpos] at this

theorem token_orthogonal {s : Set Space} (hs : s.Finite) (H : ClosedFaceData Space)
    (hH : IsExposed ℝ (convexHull ℝ s) H.carrier) (y : Space) :
    ∀ w ∈ leastFace (convexHull ℝ s) (H.foot y), ⟪y - H.foot y, w - H.foot y⟫ = 0 := by
  let z := H.foot y
  let l := innerSL ℝ (y - z)
  have hz : z ∈ l.toExposed H.carrier := exposed_at_support (H.foot_mem y)
    (fun _ hw ↦ H.foot_inequality y hw)
  have hsub := leastFace_subset (exposed_trans_finite hs hH
    (ContinuousLinearMap.toExposed.isExposed (l := l))) hz
  intro w hw
  have hw' := hsub hw
  have heq : l w = l z := le_antisymm (hz.2 _ hw'.1) (hw'.2 _ hz.1)
  rw [inner_sub_right]
  exact sub_eq_zero.mpr heq

theorem strict_receives_iff {P : Set Space} {y z : Space} (h : strictNormal P y z)
    (H : ClosedFaceData Space) (hH : IsExposed ℝ P H.carrier) :
    H.foot y = z ↔ H.carrier = leastFace P z := by
  have hin := h.1.1
  let l := innerSL ℝ (z - y)
  have hz : z ∈ l.toExposed P := ⟨hin, fun w hw ↦ by
    have := h.1.2.2 w hw
    rwa [inner_sub_right, sub_nonpos] at this⟩
  rw [H.foot_eq_iff]
  constructor
  · rintro ⟨hzH, hproj⟩
    refine Subset.antisymm (fun w hw ↦ ?_) (leastFace_subset hH hzH)
    rw [h.2]
    have hneg : z - y = -(y - z) := by abel
    have hzero := hproj w hw
    have hre : 0 ≤ ⟪z - y, w - z⟫ := by rw [hneg, inner_neg_left, neg_nonneg]; exact hzero
    rw [inner_sub_right, sub_nonneg] at hre
    exact ⟨hH.subset hw, fun u hu ↦ (hz.2 _ hu).trans hre⟩
  · intro hEq
    refine ⟨hEq.symm ▸ mem_leastFace P z, fun w hw ↦ ?_⟩
    have he := hEq.trans h.2
    have hw' : w ∈ l.toExposed P := he ▸ hw
    have hh := hw'.2 _ hin
    have hneg : y - z = -(z - y) := by abel
    rw [hneg, inner_neg_left, inner_sub_right]
    change l z ≤ l w at hh
    exact neg_nonpos.mpr (sub_nonneg.mpr hh)

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Topology

/-- Distinct limiting locations stay apart. Nearby collisions therefore refine the limit fibers. -/
theorem nearby_fibers_refine {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (p : ι → X → Space) (hp : ∀ i, Continuous (p i)) (y : X) :
    ∀ᶠ x in 𝓝 y, ∀ i j, p i x = p j x → p i y = p j y := by
  simp only [Filter.eventually_all]
  intro i j
  by_cases h : p i y = p j y
  · exact Eventually.of_forall fun _ _ ↦ h
  · have hn := ((hp i).sub (hp j)).continuousAt.eventually_ne (sub_ne_zero.mpr h)
    exact hn.mono fun _ hw he ↦ (hw (sub_eq_zero.mpr he)).elim

/-- The pointwise projection-token identity suffices to continue signed branch counts across
simultaneous events, even when several faces have the same projection. -/
theorem limiting_fiber_mass {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (p : ι → X → Space) (hp : ∀ i, Continuous (p i))
    (raw : ι → ℤ) (active : X → ι → ℤ)
    (hid : ∀ x z, (∑ i with p i x = z, active x i) = ∑ i with p i x = z, raw i)
    (y : X) (z : Space) :
    ∀ᶠ x in 𝓝 y, (∑ i with p i y = z, active x i) = ∑ i with p i y = z, active y i := by
  classical
  filter_upwards [nearby_fibers_refine p hp y] with x hx
  let S := Finset.univ.filter (fun i ↦ p i y = z)
  let g (i : ι) := p i x
  let T := S.image g
  have heq : Finset.univ.filter (fun i ↦ g i ∈ T) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_image, S]
    constructor
    · rintro ⟨j, hj, h⟩
      exact (hx _ _ h).symm.trans hj
    · intro hi
      exact ⟨_, hi, rfl⟩
  have hsum (f : ι → ℤ) : (∑ u ∈ T, ∑ i with g i = u, f i) = ∑ i ∈ S, f i := by
    rw [Finset.sum_fiberwise_eq_sum_filter, heq]
  calc
    _ = ∑ u ∈ T, ∑ i with g i = u, active x i := (hsum _).symm
    _ = ∑ u ∈ T, ∑ i with g i = u, raw i := Finset.sum_congr rfl fun u _ ↦ hid x u
    _ = ∑ i ∈ S, raw i := hsum _
    _ = _ := (hid y z).symm

theorem first_loss_has_opposite_signs {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (p : ι → X → Space) (hp : ∀ i, Continuous (p i)) (raw : ι → ℤ) (active : X → ι → ℤ)
    (hid : ∀ x z, (∑ i with p i x = z, active x i) = ∑ i with p i x = z, raw i)
    (y : X) (z : Space) (hz : ∀ i, p i y = z → active y i = 0) :
    ∀ᶠ x in 𝓝 y, (∃ i, p i y = z ∧ 0 < active x i) ↔ (∃ j, p j y = z ∧ active x j < 0) := by
  classical
  filter_upwards [limiting_fiber_mass p hp raw active hid y z] with x hx
  have hzero : (∑ i with p i y = z, active x i) = 0 := hx.trans
    (Finset.sum_eq_zero fun i hi ↦ hz i (Finset.mem_filter.mp hi).2)
  constructor
  · rintro ⟨i, hi, hpos⟩
    by_contra! h
    exact (Finset.sum_pos' (fun j hj ↦ h j (Finset.mem_filter.mp hj).2)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hpos⟩).ne' hzero
  · rintro ⟨j, hj, hneg⟩
    by_contra! h
    exact (Finset.sum_neg' (fun i hi ↦ h i (Finset.mem_filter.mp hi).2)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hneg⟩).ne hzero

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable def cornerTangent (u w : Space) := w - ⟪u, w⟫ • u

def shortMaximum (G : Set Space) (d u : Space) : Prop :=
  u ∈ G ∧ 0 < ⟪d, u⟫ ∧ ∀ w ∈ G, w ≠ u → 0 < ⟪d, cornerTangent u w⟫

def nonobtuse (G : Set Space) (u : Space) : Prop :=
  ∀ x ∈ G, ∀ w ∈ G, 0 ≤ ⟪cornerTangent u x, cornerTangent u w⟫

private theorem tangent_perp {u : Space} (hu : ‖u‖ = 1) (w : Space) :
    ⟪u, cornerTangent u w⟫ = 0 := by
  simp [cornerTangent, inner_sub_right, real_inner_smul_right, hu]

private theorem tangent_inner {u : Space} (hu : ‖u‖ = 1) (x w : Space) :
    ⟪cornerTangent u x, cornerTangent u w⟫ = ⟪x, cornerTangent u w⟫ := by
  change ⟪x - ⟪u, x⟫ • u, cornerTangent u w⟫ = _
  rw [inner_sub_left, real_inner_smul_left, tangent_perp hu, mul_zero, sub_zero]

theorem strict_inner_of_interior {C : Set Space} {d w : Space} (hd : d ∈ interior C)
    (hw : w ≠ 0) (hn : ∀ x ∈ C, 0 ≤ ⟪x, w⟫) : 0 < ⟪d, w⟫ := by
  have hc : Continuous (fun t : ℝ ↦ d - t • w) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, d - t • w ∈ C := hc.continuousAt
    (mem_interior_iff_mem_nhds.mp (by simpa using hd))
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (htpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hp := hn _ h
  rw [inner_sub_left, real_inner_smul_left] at hp
  linarith [mul_pos ht (real_inner_self_pos.mpr hw)]

theorem nonobtuse_short {G : Set Space} {u d : Space} (hu : u ∈ G) (hu1 : ‖u‖ = 1)
    (hn : nonobtuse G u) (ht : ∀ w ∈ G, w ≠ u → cornerTangent u w ≠ 0)
    (hd : d ∈ interior (ConvexCone.hull ℝ G : Set Space))
    (hdu : 0 < ⟪d, u⟫) : shortMaximum G d u := by
  refine ⟨hu, hdu, fun w hw hne ↦ strict_inner_of_interior hd (ht w hw hne) ?_⟩
  let C : ConvexCone ℝ Space := {
    carrier := {x | 0 ≤ ⟪x, cornerTangent u w⟫}
    smul_mem' := fun t ht x hx ↦ by
      change 0 ≤ ⟪t • x, cornerTangent u w⟫
      rw [real_inner_smul_left]
      exact mul_nonneg ht.le hx
    add_mem' := fun x hx y hy ↦ by
      change 0 ≤ ⟪x + y, cornerTangent u w⟫
      rw [inner_add_left]
      exact add_nonneg hx hy }
  have hsub : ConvexCone.hull ℝ G ≤ C := ConvexCone.hull_min (fun x hx ↦ by
    change 0 ≤ ⟪x, cornerTangent u w⟫
    rw [← tangent_inner hu1]
    exact hn x hx w hw)
  exact fun _ hx ↦ hsub hx

theorem exists_interior_core {G : Set Space} (hG : G.Finite) (hne : G.Nonempty)
    (hzero : 0 ∉ convexHull ℝ G) (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) :
    ∃ d ∈ interior (ConvexCone.hull ℝ G : Set Space), ∀ w ∈ G, 0 < ⟪d, w⟫ := by
  let C := ConvexCone.hull ℝ G
  let H : ClosedFaceData Space := ⟨convexHull ℝ G, hne.mono (subset_convexHull _ _),
    (hG.isCompact_convexHull ℝ).isClosed, convex_convexHull _ _⟩
  let p := H.foot 0
  have hp : p ∈ convexHull ℝ G := H.foot_mem _
  have hn : p ≠ 0 := fun h ↦ hzero (h ▸ hp)
  have hc : p ∈ C := convexHull_min ConvexCone.subset_hull C.convex hp
  have hpositive (w : Space) (hw : w ∈ G) : 0 < ⟪p, w⟫ := by
    have := H.foot_inequality 0 (w := w) (subset_convexHull ℝ G hw)
    change ⟪0 - p, w - p⟫ ≤ 0 at this
    rw [zero_sub, inner_neg_left, inner_sub_right] at this
    linarith [real_inner_self_pos.mpr hn]
  obtain ⟨q, hq⟩ := hfull
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ G, 0 < ⟪(1-t) • p + t • q, w⟫ := by
    rw [hG.eventually_all]
    intro w hw
    have hf : Continuous (fun t : ℝ ↦ ⟪(1-t) • p + t • q, w⟫) := by fun_prop
    exact continuousAt_const.eventually_lt hf.continuousAt (by simpa using hpositive w hw)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht', h⟩ := (htpos.and (htlt.and (he.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨_, C.convex.openSegment_self_interior_subset_interior hc hq
    ⟨1-t, t, sub_pos.mpr ht', ht, by ring, rfl⟩, h⟩


private theorem unit_inner_lt {u w : Space} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne : w ≠ u) :
    ⟪u, w⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hu, hw, real_inner_comm u w] at hp
  linarith

theorem side_short_maximum {G : Set Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (l : StrongDual ℝ Space) {d a : Space} (ha : a ∈ G) (hside : 0 < l a)
    (hcore : ∀ w ∈ G, 0 < ⟪d, w⟫)
    (hcut : ∀ q ∈ ConvexCone.hull ℝ G, l q = 0 → ‖q‖ = 1 → ⟪d, a⟫ < ⟪d, q⟫) :
    ∃ u, 0 < l u ∧ shortMaximum G d u := by
  let S := {w ∈ G | 0 < l w}
  have hs : S.Finite := hG.subset fun _ hw ↦ hw.1
  obtain ⟨u, huS, hmin⟩ := Set.exists_min_image S (fun w : Space ↦ ⟪d, w⟫) hs ⟨a, ha, hside⟩
  obtain ⟨hu, hlu⟩ := huS
  have huu := hunit u hu
  have hdu := hcore u hu
  have hbound {w : Space} (hw : w ∈ S) : ⟪d, u⟫ ≤ ⟪d, w⟫ := hmin _ hw
  have hda := hbound (w := a) ⟨ha, hside⟩
  refine ⟨u, hlu, hu, hdu, fun w hw hne ↦ ?_⟩
  rw [cornerTangent, inner_sub_right, real_inner_smul_right]
  have hlt : ⟪u, w⟫ * ⟪d, u⟫ < ⟪d, u⟫ := by
    simpa using mul_lt_mul_of_pos_right (unit_inner_lt huu (hunit _ hw) hne) hdu
  rcases lt_trichotomy 0 (l w) with hpos | hz | hneg
  · linarith [hbound (w := w) ⟨hw, hpos⟩]
  · have := hcut _ (ConvexCone.subset_hull hw) hz.symm (hunit _ hw)
    linarith
  let b := l u
  let c := -(l w)
  let v := c • u + b • w
  have hc : 0 < c := neg_pos.mpr hneg
  have hb : 0 < b := hlu
  have hv : v ∈ ConvexCone.hull ℝ G := (ConvexCone.hull ℝ G).add_mem
    ((ConvexCone.hull ℝ G).smul_mem hc (ConvexCone.subset_hull hu))
    ((ConvexCone.hull ℝ G).smul_mem hb (ConvexCone.subset_hull hw))
  have hlv : l v = 0 := by simp [v, c, b, map_add, map_smul]; ring
  have hdv : ⟪d, v⟫ = c * ⟪d, u⟫ + b * ⟪d, w⟫ := by simp [v, inner_add_right, real_inner_smul_right]
  have hvne : v ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at hdv
    linarith [mul_pos hc hdu, mul_pos hb (hcore _ hw)]
  have hnorm := norm_pos_iff.mpr hvne
  have hq := hcut (‖v‖⁻¹ • v) ((ConvexCone.hull ℝ G).smul_mem (inv_pos.mpr hnorm) hv)
    (by simp [hlv]) (by simp [norm_smul, hnorm.ne'])
  rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hnorm] at hq
  have huv := real_inner_le_norm u v
  rw [huu, one_mul] at huv
  have hstrict : ⟪d, u⟫ * ⟪u, v⟫ < ⟪d, v⟫ :=
    (mul_le_mul_of_nonneg_left huv hdu.le).trans_lt
    ((mul_le_mul_of_nonneg_right hda hnorm.le).trans_lt hq)
  rw [hdv] at hstrict
  have huv' : ⟪u, v⟫ = c + b * ⟪u, w⟫ := by
    simp [v, inner_add_right, real_inner_smul_right, huu]
  rw [huv'] at hstrict
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le h]


private noncomputable def tangentMap (u : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (innerSL ℝ u).smulRight u

private theorem tangentMap_apply (u x : Space) : tangentMap u x = cornerTangent u x := rfl

theorem exposed_ray_has_short_direction {G : Set Space} (hG : G.Finite) {u : Space}
    (hu : u ∈ G) (hu1 : ‖u‖ = 1) (hne : (G \ {u}).Nonempty)
    (l : StrongDual ℝ Space) (hlu : l u = 0)
    (hsep : ∀ w ∈ G, w ≠ u → 0 < l w)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) :
    ∃ d ∈ interior (ConvexCone.hull ℝ G : Set Space), shortMaximum G d u := by
  let C := ConvexCone.hull ℝ G
  let T := tangentMap u '' (G \ {u})
  have hT : T.Finite := (hG.sdiff (t := {u})).image _
  have hneT : T.Nonempty := hne.image _
  let K : ClosedFaceData Space := ⟨convexHull ℝ T, hneT.mono (subset_convexHull _ _),
    (hT.isCompact_convexHull ℝ).isClosed, convex_convexHull _ _⟩
  let p := K.foot 0
  have hp : p ∈ convexHull ℝ T := K.foot_mem _
  have hpos : convexHull ℝ T ⊆ {v | 0 < l v} := by
    refine convexHull_min ?_ ((convex_Ioi (0 : ℝ)).linear_preimage l.toLinearMap)
    rintro _ ⟨w, ⟨hw, hwu⟩, rfl⟩
    change 0 < l (w - ⟪u, w⟫ • u)
    simpa [map_sub, hlu] using hsep _ hw hwu
  have hpne : p ≠ 0 := by
    have := hpos hp
    change 0 < l p at this
    rintro h
    simp [h] at this
  have hpw (w : Space) (hw : w ∈ G) (hwu : w ≠ u) : 0 < ⟪p, cornerTangent u w⟫ := by
    have h := K.foot_inequality 0 (w := cornerTangent u w) (subset_convexHull ℝ T
      ⟨w, ⟨hw, hwu⟩, rfl⟩)
    change ⟪0-p, cornerTangent u w - p⟫ ≤ 0 at h
    rw [zero_sub, inner_neg_left, inner_sub_right] at h
    linarith [real_inner_self_pos.mpr hpne]
  change p ∈ convexHull ℝ ((tangentMap u).toLinearMap '' (G \ {u})) at hp
  rw [← (tangentMap u).toLinearMap.image_convexHull] at hp
  obtain ⟨w, hw, hwp⟩ := hp
  have hwC : w ∈ C := convexHull_min (sdiff_subset.trans ConvexCone.subset_hull) C.convex hw
  let k := |⟪w, u⟫| + 1
  let b := w + k • u
  have hk : 0 < k := by dsimp [k]; positivity
  have hb : b ∈ C := C.add_mem hwC (C.smul_mem hk (ConvexCone.subset_hull hu))
  have hbu : 0 < ⟪b, u⟫ := by
    simp [b, k, inner_add_left, hu1, real_inner_smul_left]
    linarith [neg_abs_le ⟪w,u⟫]
  have hbt (v : Space) (hv : v ∈ G) (hvu : v ≠ u) : 0 < ⟪b, cornerTangent u v⟫ := by
    simp only [b, inner_add_left, real_inner_smul_left, tangent_perp hu1, mul_zero, add_zero]
    rw [← tangent_inner hu1]
    change 0 < ⟪tangentMap u w, cornerTangent u v⟫
    exact hwp.symm ▸ hpw v hv hvu
  let U := {d | shortMaximum G d u}
  have openU : IsOpen U := by
    have huEq : U = {d : Space | 0 < ⟪d, u⟫} ∩
        ⋂ v ∈ G \ {u}, {d : Space | 0 < ⟪d, cornerTangent u v⟫} := by
      ext d
      simp [U, shortMaximum, hu]
    rw [huEq]
    exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      ((hG.sdiff (t := {u})).isOpen_biInter fun _ _ ↦
        isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hbc : b ∈ closure (interior (C : Set Space)) := by
    rw [C.convex.closure_interior_eq_closure_of_nonempty_interior hfull]
    exact subset_closure hb
  obtain ⟨d, hdU, hd⟩ := mem_closure_iff.mp hbc U openU ⟨hu, hbu, hbt⟩
  exact ⟨d, hd, hdU⟩

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped RealInnerProductSpace

def skewLink (G : Set Space) : Prop :=
  ∀ d ∈ interior (ConvexCone.hull ℝ G : Set Space), ∀ u v w,
    shortMaximum G d u → shortMaximum G d v → shortMaximum G d w →
    u = v ∨ u = w ∨ v = w

theorem corner_product_bound {G : Set Space} {u : Space} (hu : ‖u‖ = 1) (h : nonobtuse G u)
    {w : Space} (hw : w ∈ G) {d : Space} (hd : d ∈ ConvexCone.hull ℝ G) :
    ⟪w, u⟫ * ⟪u, d⟫ ≤ ⟪w, d⟫ := by
  let l := innerSL ℝ w - ⟪w, u⟫ • innerSL ℝ u
  let C : ConvexCone ℝ Space := {
    carrier := {d | 0 ≤ l d}
    smul_mem' := fun t ht x hx ↦ by
      change 0 ≤ l (t • x)
      rw [map_smul]
      exact mul_nonneg ht.le hx
    add_mem' := fun x hx y hy ↦ by
      change 0 ≤ l (x + y)
      rw [map_add]
      exact add_nonneg hx hy }
  have hsub : ConvexCone.hull ℝ G ≤ C := by
    apply ConvexCone.hull_min
    intro x hx
    have h' := h _ hw _ hx
    simp only [cornerTangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h'
    change 0 ≤ ⟪w, x⟫ - ⟪w, u⟫ * ⟪u, x⟫
    linarith [mul_comm ⟪u, x⟫ ⟪w, u⟫]
  exact sub_nonneg.mp (hsub hd : 0 ≤ ⟪w, d⟫ - ⟪w, u⟫ * ⟪u, d⟫)

theorem selector_core {G : Set Space} {u v d : Space} (hu : u ∈ G) (hv : v ∈ G)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (hU : nonobtuse G u) (hV : nonobtuse G v)
    (hcover : ∀ w ∈ G, 0 < ⟪w, u⟫ ∨ 0 < ⟪w, v⟫) (hd : d ∈ ConvexCone.hull ℝ G) :
    (∀ w ∈ G, 0 < ⟪w, d⟫) ↔ 0 < ⟪u, d⟫ ∧ 0 < ⟪v, d⟫ := by
  refine ⟨fun h ↦ ⟨h u hu, h v hv⟩, ?_⟩
  rintro ⟨hdu, hdv⟩ w hw
  rcases hcover _ hw with h | h
  · exact lt_of_lt_of_le (mul_pos h hdu) (corner_product_bound hu1 hU hw hd)
  · exact lt_of_lt_of_le (mul_pos h hdv) (corner_product_bound hv1 hV hw hd)

theorem positive_selector_sum {G : Set Space} {u v : Space} (hu : u ∈ G) (hv : v ∈ G)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (hU : nonobtuse G u) (hV : nonobtuse G v)
    (hangle : -1 < ⟪u, v⟫) (hcover : ∀ w ∈ G, 0 < ⟪w, u⟫ ∨ 0 < ⟪w, v⟫)
    {d : Space} (hd : d ∈ ConvexCone.hull ℝ G) : 0 < ⟪d, u + v⟫ := by
  let C : ConvexCone ℝ Space := {
    carrier := {x | 0 < ⟪x, u+v⟫}
    smul_mem' := fun t ht x hx ↦ by
      change 0 < ⟪t • x, u+v⟫
      rw [real_inner_smul_left]
      exact mul_pos ht hx
    add_mem' := fun x hx y hy ↦ by
      change 0 < ⟪x+y, u+v⟫
      rw [inner_add_left]
      exact add_pos hx hy }
  have hsub : ConvexCone.hull ℝ G ≤ C := by
    apply ConvexCone.hull_min
    intro w hw
    change 0 < ⟪w, u+v⟫
    rw [inner_add_right]
    rcases hcover _ hw with hp | hp
    · have h := corner_product_bound hu1 hU hw (ConvexCone.subset_hull hv)
      nlinarith [mul_pos hp (show 0 < 1 + ⟪u,v⟫ by linarith)]
    · have h := corner_product_bound hv1 hV hw (ConvexCone.subset_hull hu)
      rw [← real_inner_comm u v] at hangle
      nlinarith [mul_pos hp (show 0 < 1 + ⟪v,u⟫ by linarith)]
  exact hsub hd


private theorem inner_nonnegative_on_cone {G : Set Space} {u : Space}
    (h : ∀ w ∈ G, 0 ≤ ⟪w, u⟫) {x : Space} (hx : x ∈ ConvexCone.hull ℝ G) :
    0 ≤ ⟪x, u⟫ := by
  let C : ConvexCone ℝ Space := {
    carrier := {x | 0 ≤ ⟪x,u⟫}
    smul_mem' := fun t ht x hx ↦ by
      change 0 ≤ ⟪t • x, u⟫
      rw [real_inner_smul_left]
      exact mul_nonneg ht.le hx
    add_mem' := fun x hx y hy ↦ by
      change 0 ≤ ⟪x+y, u⟫
      rw [inner_add_left]
      exact add_nonneg hx hy }
  exact (ConvexCone.hull_min (C := C) h) hx

def exposedRay (G : Set Space) (u : Space) : Prop :=
  ∃ l : StrongDual ℝ Space, l u = 0 ∧ ∀ w ∈ G, w ≠ u → 0 < l w

private theorem tangent_ne_of_exposed {G : Set Space} {u w : Space} (hu : exposedRay G u)
    (hw : w ∈ G) (hne : w ≠ u) : cornerTangent u w ≠ 0 := by
  obtain ⟨l, hlu, hs⟩ := hu
  intro he
  have hh := congrArg l he
  simp [cornerTangent, map_sub, hlu] at hh
  exact (hs w hw hne).ne' hh

theorem selectors_obtuse {G : Set Space} (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1) (hexp : ∀ w ∈ G, exposedRay G w)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty)
    (hskew : skewLink G) {u v w : Space} (hu : u ∈ G) (hv : v ∈ G) (hw : w ∈ G)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hU : nonobtuse G u) (hV : nonobtuse G v)
    (hcover : ∀ a ∈ G, 0 < ⟪a, u⟫ ∨ 0 < ⟪a, v⟫) : ⟪u, v⟫ < 0 := by
  by_contra! h
  have hwuv : ∀ a ∈ G, 0 ≤ ⟪a, u⟫ ∧ 0 ≤ ⟪a, v⟫ := by
    intro a ha
    rcases hcover a ha with h₁ | h₂
    · exact ⟨h₁.le, (mul_nonneg h₁.le h).trans (corner_product_bound (hunit _ hu) hU ha
        (ConvexCone.subset_hull hv))⟩
    · rw [real_inner_comm v u] at h
      exact ⟨(mul_nonneg h₂.le h).trans (corner_product_bound (hunit _ hv) hV ha
        (ConvexCone.subset_hull hu)), h₂.le⟩
  obtain ⟨l, hlw, hl⟩ := hexp w hw
  obtain ⟨d, hd, hwd⟩ := exposed_ray_has_short_direction hG hw (hunit _ hw)
    ⟨u, hu, huw⟩ l hlw hl hfull
  have hnonzero a (ha : a ∈ G) : a ≠ 0 := by
    rintro rfl
    simpa using hunit _ ha
  have hdu := strict_inner_of_interior hd (hnonzero _ hu) (fun x hx ↦
    inner_nonnegative_on_cone (fun a ha ↦ (hwuv a ha).1) hx)
  have hdv := strict_inner_of_interior hd (hnonzero _ hv) (fun x hx ↦
    inner_nonnegative_on_cone (fun a ha ↦ (hwuv a ha).2) hx)
  have hthree := hskew d hd u v w
    (nonobtuse_short hu (hunit _ hu) hU (fun _ ↦ tangent_ne_of_exposed (hexp _ hu)) hd hdu)
    (nonobtuse_short hv (hunit _ hv) hV (fun _ ↦ tangent_ne_of_exposed (hexp _ hv)) hd hdv) hwd
  exact hthree.elim huv (fun e ↦ e.elim huw hvw)

end OMA.TenNormals

/-! ## Alternating sums on a section -/

namespace OMA.TenNormals

open Set
open scoped Classical

/-- Give the empty face weight minus one so passing to a vertex section reverses every sign. -/
noncomputable def augmentedWeight (F : Set Space) : ℤ :=
  if F.Nonempty then (-1 : ℤ) ^ affineDim F else -1

noncomputable def familyMass (A : Set (Set Space)) : ℤ :=
  if h : A.Finite then ∑ F ∈ h.toFinset, augmentedWeight F else 0

theorem familyMass_eq_sum {A : Set (Set Space)} (ha : A.Finite) :
    familyMass A = ∑ F ∈ ha.toFinset, augmentedWeight F := dif_pos ha

theorem familyMass_union {A B : Set (Set Space)} (ha : A.Finite) (hb : B.Finite) (hd : Disjoint A B) :
    familyMass (A ∪ B) = familyMass A + familyMass B := by
  rw [familyMass_eq_sum (ha.union hb),familyMass_eq_sum ha,familyMass_eq_sum hb]
  have he : (ha.union hb).toFinset = ha.toFinset ∪ hb.toFinset := by ext; simp
  rw [he,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ h h' ↦ hd.le_bot ⟨ha.mem_toFinset.mp h,hb.mem_toFinset.mp h'⟩

theorem familyMass_const {A : Set (Set Space)} (ha : A.Finite) {k : ℤ} (h : ∀ F ∈ A, augmentedWeight F = k) :
    familyMass A = A.ncard * k := by
  rw [familyMass_eq_sum ha,ncard_eq_toFinset_card _ ha]
  simp [Finset.sum_congr rfl (s₁ := ha.toFinset) (fun F hf ↦ h F (ha.mem_toFinset.mp hf))]

theorem familyMass_eq_neg_of_equiv {A B : Set (Set Space)} (ha : A.Finite) (hb : B.Finite)
    (e : A ≃ B) (h : ∀ a : A, augmentedWeight a.val = -augmentedWeight (e a).val) :
    familyMass A = -familyMass B := by
  let := ha.fintype
  let := hb.fintype
  have he (S : Set (Set Space)) (hs : S.Finite) [Fintype S] :
      familyMass S = ∑ x : S, augmentedWeight x.val := by
    rw [familyMass_eq_sum hs]
    exact (Finset.sum_subtype _ (by simp) _)
  rw [he A ha,he B hb,← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv e _ _ h

def lowerFaces (P : Set Space) (D : Set Space) (f : StrongDual ℝ Space) (c : ℝ) :=
  {F | IsExposed ℝ P F ∧ F ≠ P ∧ D ⊆ F ∧ ∀ x ∈ F, f x ≤ c}

theorem finite_lowerFaces {s D : Set Space} (hs : s.Finite) (f : StrongDual ℝ Space) (c : ℝ) :
    (lowerFaces (convexHull ℝ s) D f c).Finite := (finite_exposed hs).subset fun _ h ↦ h.1

theorem polygon_low_mass {s : Set Space} (hs : s.Finite) (hd : affineDim (convexHull ℝ s) ≤ 2)
    (f : StrongDual ℝ Space) (c : ℝ) (hp : (convexHull ℝ s).Nonempty)
    (hproper : ∀ F ∈ ((fun x : Space ↦ ({x} : Set Space)) '' markedVertices (convexHull ℝ s) f c)
        ∪ markedEdges (convexHull ℝ s) f c, F ≠ convexHull ℝ s) :
    familyMass (lowerFaces (convexHull ℝ s) ∅ f c) =
      -1 + ((markedVertices (convexHull ℝ s) f c).ncard : ℤ) - (markedEdges (convexHull ℝ s) f c).ncard := by
  let P := convexHull ℝ s
  let A := markedVertices P f c
  let B := (fun x : Space ↦ ({x} : Set Space)) '' A
  let C := markedEdges P f c
  let O : Set (Set Space) := {∅}
  have hA : A.Finite := (finite_vertices hs).sep _
  have hB : B.Finite := hA.image _
  have hC : C.Finite := (finite_edges hs).sep _
  have ho : O.Finite := finite_singleton _
  have eqset : lowerFaces P ∅ f c = (O ∪ B) ∪ C := by
    ext F
    constructor
    · rintro ⟨he,hne,_,hm⟩
      rcases F.eq_empty_or_nonempty with rfl | hn
      · exact Or.inl (Or.inl rfl)
      rcases polygon_face_dimension hd he hn hne with h0 | h1
      · obtain ⟨v,hv⟩ := hn
        have hsing := (affineDim_eq_zero_iff.mp h0).eq_singleton_of_mem hv
        exact Or.inl (Or.inr ⟨v,⟨(hsing ▸ he : IsExposed ℝ P {v}).isExtreme.mem_extremePoints,hm _ hv⟩,hsing.symm⟩)
      · exact Or.inr ⟨⟨he,h1⟩,hm⟩
    · rintro ((rfl | ⟨v,hv,rfl⟩) | he)
      · exact ⟨isExposed_empty,hp.ne_empty.symm,Subset.rfl,fun _ h ↦ h.elim⟩
      · exact ⟨(finite_vertex_iff_exposed hs).mp hv.1,hproper _ (Or.inl ⟨v,hv,rfl⟩),empty_subset _,
          fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ hv.2⟩
      · exact ⟨he.1.1,hproper _ (Or.inr he),empty_subset _,he.2⟩
  have disOB : Disjoint O B := disjoint_left.mpr (by rintro _ rfl ⟨v,_,h⟩; exact (singleton_nonempty v).ne_empty h)
  have disC : Disjoint (O ∪ B) C := by
    apply disjoint_left.mpr
    rintro F (rfl | ⟨v,_,rfl⟩) h
    · have h0 := affineDim_eq_zero_iff.mpr (subsingleton_empty : (∅ : Set Space).Subsingleton)
      have := h.1.2
      omega
    · have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v))
      have h1 : affineDim ({v} : Set Space) = 1 := h.1.2
      omega
  have mO : familyMass O = -1 := by
    rw [familyMass_const ho (k := -1) (by rintro _ rfl; simp [augmentedWeight])]
    simp [O]
  have mB : familyMass B = (A.ncard : ℤ) := by
    rw [familyMass_const hB (k := 1) (by
      rintro _ ⟨v,_,rfl⟩
      simp [augmentedWeight,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v))])]
    rw [mul_one, ncard_image_of_injective _ singleton_injective]
  have mC : familyMass C = -(C.ncard : ℤ) := by
    rw [familyMass_const hC (k := -1) (by
      intro E he
      have hn : E.Nonempty := by
        obtain ⟨a,b,_,h,_⟩ := affineDim_one_vertices hs he.1
        exact h.symm ▸ ⟨a,left_mem_segment ℝ a b⟩
      simp [augmentedWeight,hn,he.1.2])]
    simp
  rw [eqset,familyMass_union (ho.union hB) hC disC,familyMass_union ho hB disOB,mO,mB,mC]
  rfl

theorem hull_above_vertex {s : Set Space} (hs : s.Finite) (f : StrongDual ℝ Space) {c : ℝ}
    (h : ∃ x ∈ convexHull ℝ s, c < f x) : ∃ x ∈ polygonVertices (convexHull ℝ s), c < f x := by
  by_contra! hno
  obtain ⟨x,hx,hlt⟩ := h
  have hle := convexHull_min hno (convex_halfSpace_le f.toLinearMap.isLinear c)
  unfold polygonVertices at hle
  rw [(finite_hull_extreme_generators hs).2] at hle
  exact hlt.not_ge (hle hx)

theorem low_mass_with_above {s : Set Space} (hs : s.Finite) (hd : affineDim (convexHull ℝ s) ≤ 2)
    (f : StrongDual ℝ Space) (c : ℝ) (habove : ∃ x ∈ convexHull ℝ s, c < f x) :
    familyMass (lowerFaces (convexHull ℝ s) ∅ f c) =
      if ∀ x ∈ convexHull ℝ s, c < f x then -1 else 0 := by
  obtain ⟨p,hp,hgt⟩ := habove
  have hv := hull_above_vertex hs f ⟨p,hp,hgt⟩
  have hproper : ∀ F ∈ ((fun x : Space ↦ ({x} : Set Space)) '' markedVertices (convexHull ℝ s) f c)
        ∪ markedEdges (convexHull ℝ s) f c, F ≠ convexHull ℝ s := by
    rintro _ (⟨v,hv,rfl⟩ | he) h
    · have e := mem_singleton_iff.mp (h.symm ▸ hp)
      exact hgt.not_ge (e.symm ▸ hv.2)
    · exact hgt.not_ge (he.2 _ (h.symm ▸ hp))
  rw [polygon_low_mass hs hd f c ⟨p,hp⟩ hproper]
  let P := convexHull ℝ s
  change -1 + ((markedVertices P f c).ncard : ℤ) - (markedEdges P f c).ncard = _
  by_cases hall : ∀ x ∈ P, c < f x
  · rw [if_pos hall]
    have hV : markedVertices P f c = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      (hall _ (extremePoints_subset hx.1)).not_ge hx.2
    have hE : markedEdges P f c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E he
      obtain ⟨a,b,_,h,_⟩ := affineDim_one_vertices hs he.1
      have ha := h.symm ▸ left_mem_segment ℝ a b
      exact (hall a (he.1.1.subset ha)).not_ge (he.2 a ha)
    simp [hV,hE]
  rw [if_neg hall]
  have hmark : (markedVertices P f c).Nonempty := by
    by_contra! h
    apply hall
    have hvlt : polygonVertices P ⊆ {x | c < f x} := by
      intro x hx
      exact lt_of_not_ge fun hl ↦ (h ▸ (show x ∈ markedVertices P f c from ⟨hx,hl⟩) : x ∈ (∅ : Set Space))
    have hh := convexHull_min hvlt (convex_halfSpace_gt f.toLinearMap.isLinear c)
    have hg : convexHull ℝ (polygonVertices P) = P := (finite_hull_extreme_generators hs).2
    exact fun x hx ↦ hh (hg.symm ▸ hx)
  by_cases h2 : affineDim P = 2
  · have hblock : (markedVertices P f c).ncard = (markedEdges P f c).ncard + 1 := polygon_halfplane_block hs h2 f c hmark hv
    omega
  have hE : markedEdges P f c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro E he
    have hn : E.Nonempty := by
      obtain ⟨a,b,_,h,_⟩ := affineDim_one_vertices hs he.1
      exact ⟨a,h.symm ▸ left_mem_segment ℝ a b⟩
    have hlt := exposed_affineDim_lt he.1.1 hn (hproper E (Or.inr he))
    have h1 := he.1.2
    change affineDim P ≤ 2 at hd
    change affineDim E < affineDim P at hlt
    omega
  have h1 : affineDim P = 1 := by
    by_contra h
    change affineDim P ≤ 2 at hd
    have h0 := affineDim_eq_zero_iff.mp (show affineDim P = 0 by omega)
    obtain ⟨v,hv,hvle⟩ := hmark
    exact hgt.not_ge (h0 (extremePoints_subset hv) hp ▸ hvle)
  obtain ⟨a,b,hab,_,hvert⟩ := affineDim_one_vertices hs (E := P) ⟨IsExposed.refl _,h1⟩
  rw [inter_eq_right.mpr (show polygonVertices P ⊆ P from extremePoints_subset)] at hvert
  obtain ⟨v,hv,hvgt⟩ := hv
  have hva : v ∈ ({a,b} : Set Space) := hvert ▸ hv
  have hVsub : (markedVertices P f c).Subsingleton := by
    intro x hx y hy
    have hxa := hvert ▸ hx.1
    have hya := hvert ▸ hy.1
    have hxv : x ≠ v := fun e ↦ hvgt.not_ge (e ▸ hx.2)
    have hyv : y ≠ v := fun e ↦ hvgt.not_ge (e ▸ hy.2)
    simp only [mem_insert_iff,mem_singleton_iff] at hva hxa hya
    grind
  obtain ⟨x,hx⟩ := hmark
  have he := hVsub.eq_singleton_of_mem hx
  simp [he,hE]

end OMA.TenNormals

/-! ## Descent through a face containing a vertex -/

namespace OMA.TenNormals

open Set
open scoped Classical

variable {s : Set Space} {v : Space} {F D B J : Set Space}

theorem trace_full (hF : IsExposed ℝ (convexHull ℝ s) F)
    (hvF : v ∈ F) (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B) :
    F = convexHull ℝ s ↔ B = vertexSection s v := by
  have hall : vertexFaceTrace s v (convexHull ℝ s) (vertexSection s v) :=
    fun x hx he ↦ iff_of_true (subset_convexHull ℝ s hx) (radialPoint_mem hx he)
  have he := trace_inclusion (IsExposed.refl _) hF hvF (IsExposed.refl _) hB hall ht
  exact ⟨fun h ↦ Subset.antisymm hB.subset (he.mp h.ge),fun h ↦ Subset.antisymm hF.subset (he.mpr h.ge)⟩

theorem trace_halfspace (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hF : IsExposed ℝ (convexHull ℝ s) F)
    (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B) (f : StrongDual ℝ Space) :
    (∀ x ∈ F, f x ≤ f v) ↔ ∀ b ∈ B, f b ≤ 0 := by
  constructor
  · intro h
    rw [vertexSection_eq] at hB
    rw [exposed_eq_generated hB]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear 0)
    rintro _ ⟨⟨x, ⟨hx,hne⟩,rfl⟩,hf⟩
    exact (radialPoint_eval hv f hx hne).mpr (h x ((ht x hx hne).mpr hf))
  · intro h
    rw [exposed_eq_generated hF]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro x ⟨hx,hF⟩
    by_cases he : x = v
    · exact le_of_eq (congrArg f he)
    · exact (radialPoint_eval hv f hx he).mp (h _ ((ht x hx he).mp hF))

def strictOutside (s D : Set Space) (f : StrongDual ℝ Space) (c : ℝ) :=
  ∀ x ∈ s, x ∉ D → c < f x

theorem trace_strictOutside (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hvD : v ∈ D)
    (ht : vertexFaceTrace s v D J) (f : StrongDual ℝ Space) :
    strictOutside s D f (f v) ↔ strictOutside (sectionGenerators s v) J f 0 := by
  constructor
  · rintro h _ ⟨x,⟨hx,hne⟩,rfl⟩ hj
    exact lt_of_not_ge fun hle ↦ (h x hx (fun hxD ↦ hj ((ht x hx hne).mp hxD))).not_ge
      ((radialPoint_eval hv f hx hne).mp hle)
  · intro h x hx hn
    have hne : x ≠ v := fun he ↦ hn (he.symm ▸ hvD)
    have hgt := h _ ⟨x,⟨hx,hne⟩,rfl⟩ (fun hj ↦ hn ((ht x hx hne).mpr hj))
    exact lt_of_not_ge fun hle ↦ hgt.not_ge ((radialPoint_eval hv f hx hne).mpr hle)

theorem trace_weight (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hF : IsExposed ℝ (convexHull ℝ s) F)
    (hvF : v ∈ F) (hB : IsExposed ℝ (vertexSection s v) B) (ht : vertexFaceTrace s v F B) :
    augmentedWeight F = -augmentedWeight B := by
  rcases B.eq_empty_or_nonempty with rfl | hn
  · have h := trace_direction hv hF hvF hB ht
    rw [Submodule.span_empty] at h
    have h0 : affineDim F = 0 := by unfold affineDim; rw [h]; simp
    simp [augmentedWeight,show F.Nonempty from ⟨v,hvF⟩,h0]
  · have h := vertexSection_rank_shift hv hF hvF hB ht hn
    simp [augmentedWeight,show F.Nonempty from ⟨v,hvF⟩,hn,h,pow_succ]

theorem vertex_mass_descent (hs : s.Finite) (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hD : IsExposed ℝ (convexHull ℝ s) D) (hvD : v ∈ D)
    (hJ : IsExposed ℝ (vertexSection s v) J) (ht : vertexFaceTrace s v D J) (f : StrongDual ℝ Space) :
    familyMass (lowerFaces (convexHull ℝ s) D f (f v)) =
      -familyMass (lowerFaces (vertexSection s v) J f 0) := by
  let X := {F : Set Space // IsExposed ℝ (convexHull ℝ s) F ∧ v ∈ F}
  let Y := {B : Set Space // IsExposed ℝ (vertexSection s v) B}
  let iso := vertexSectionOrderIso s v hv
  let A := lowerFaces (convexHull ℝ s) D f (f v)
  let C := lowerFaces (vertexSection s v) J f 0
  have spec (F : X) : vertexFaceTrace s v F.val (iso F).val :=
    (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec.2
  have spec' (B : Y) : vertexFaceTrace s v (iso.symm B).val B.val := by simpa using spec (iso.symm B)
  have pred {F : X} {B : Y} (h : vertexFaceTrace s v F.val B.val) : F.val ∈ A ↔ B.val ∈ C := by
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    rw [and_iff_right F.property.1,and_iff_right B.property,
      ne_eq, trace_full F.property.1 F.property.2 B.property h,
      trace_inclusion hD F.property.1 F.property.2 hJ B.property ht h,
      trace_halfspace hv F.property.1 B.property h]
  let pack (F : A) : X := ⟨F.val,F.property.1,F.property.2.2.1 hvD⟩
  let pack' (B : C) : Y := ⟨B.val,B.property.1⟩
  let e : A ≃ C := {
    toFun F := ⟨(iso (pack F)).val,(pred (spec (pack F))).mp F.property⟩
    invFun B := ⟨(iso.symm (pack' B)).val,(pred (spec' (pack' B))).mpr B.property⟩
    left_inv F := Subtype.ext (congrArg (fun x : X ↦ x.val) (iso.symm_apply_apply (pack F)))
    right_inv B := Subtype.ext (congrArg (fun b : Y ↦ b.val) (iso.apply_symm_apply (pack' B))) }
  have hc : C.Finite := by
    dsimp [C]
    rw [vertexSection_eq]
    exact finite_lowerFaces ((hs.sdiff (t := {v})).image _) _ _
  exact familyMass_eq_neg_of_equiv (finite_lowerFaces hs _ _) hc e (fun F ↦
    trace_weight hv (pack F).property.1 (pack F).property.2 (iso (pack F)).property (spec (pack F)))

/-- Take vertex sections along the given face until the remaining face is empty. The final section
has dimension at most two, where the closed half-plane count determines its signed sum. -/
theorem lower_mass_at_face {s D : Set Space} (hs : s.Finite) (hD : IsExposed ℝ (convexHull ℝ s) D)
    (hn : D.Nonempty) (f : StrongDual ℝ Space) (c : ℝ) (hlevel : ∀ x ∈ D, f x = c)
    (habove : ∃ x ∈ convexHull ℝ s, c < f x) :
    familyMass (lowerFaces (convexHull ℝ s) D f c) =
      if strictOutside s D f c then augmentedWeight D else 0 := by
  obtain ⟨v,hv⟩ := (hD.isCompact (hs.isCompact_convexHull (𝕜 := ℝ))).extremePoints_nonempty hn
  have hvD := extremePoints_subset hv
  have hvP := (hD.isExtreme.extremePoints_subset_extremePoints) hv
  have hv' := (finite_vertex_iff_exposed hs).mp hvP
  obtain ⟨J,hJ,ht⟩ := vertexFaceTrace_down hv' hD hvD
  have hc := hlevel v hvD
  subst c
  rw [vertex_mass_descent hs hv' hD hvD hJ ht f,trace_strictOutside hv' hvD ht f,trace_weight hv' hD hvD hJ ht]
  let R := sectionGenerators s v
  have hR : R.Finite := (hs.sdiff (t := {v})).image _
  have hfull : vertexFaceTrace s v (convexHull ℝ s) (vertexSection s v) := fun x hx he ↦
    iff_of_true (subset_convexHull ℝ s hx) (radialPoint_mem hx he)
  have aboveQ : ∃ x ∈ vertexSection s v, 0 < f x := by
    by_contra! h
    obtain ⟨x,hx,hlt⟩ := habove
    exact hlt.not_ge (((trace_halfspace hv' (IsExposed.refl _) (IsExposed.refl _) hfull f).mpr h) x hx)
  have hPpos : 0 < affineDim (convexHull ℝ s) := by
    by_contra! he
    have hsub := affineDim_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    obtain ⟨x,hx,hlt⟩ := habove
    exact hlt.ne (congrArg f (hsub (hD.subset hvD) hx))
  have hshift := vertexSection_dim hv' hPpos
  have hmax := affineDim_le_ambient (convexHull ℝ s)
  rw [finrank_euclideanSpace_fin] at hmax
  have hbound : affineDim (vertexSection s v) ≤ 2 := by omega
  have levQ : ∀ x ∈ J, f x = 0 := by
    have hb := (trace_halfspace hv' hD hJ ht f).mp (fun x hx ↦ (hlevel x hx).le)
    have ha := (trace_halfspace hv' hD hJ ht (-f)).mp (fun x hx ↦ neg_le_neg (hlevel x hx).ge)
    exact fun x hx ↦ le_antisymm (hb x hx) (neg_nonpos.mp (ha x hx))
  rw [vertexSection_eq] at aboveQ hbound hJ ⊢
  rcases J.eq_empty_or_nonempty with rfl | hnJ
  · rw [low_mass_with_above hR hbound f 0 aboveQ]
    have he : (∀ x ∈ convexHull ℝ R, 0 < f x) ↔ strictOutside R ∅ f 0 := by
      exact ⟨fun h x hx _ ↦ h x (subset_convexHull ℝ R hx),
        fun h ↦ convexHull_min (fun x hx ↦ h x hx (notMem_empty _)) (convex_halfSpace_gt f.toLinearMap.isLinear 0)⟩
    rw [he]
    split <;> simp [augmentedWeight]
  · rw [lower_mass_at_face hR hJ hnJ f 0 levQ aboveQ]
    split <;> simp
termination_by affineDim D
decreasing_by
  have h := vertexSection_rank_shift hv' hD hvD ((vertexSection_eq s v).symm ▸ hJ) ht hnJ
  omega

end OMA.TenNormals

/-! ## Proper faces and projection tokens -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

def ProperFace (s : Set Space) :=
  {F : Set Space // IsExposed ℝ (convexHull ℝ s) F ∧ F.Nonempty ∧ F ≠ convexHull ℝ s}

namespace ProperFace

variable {s : Set Space}

def carrier (H : ProperFace s) : Set Space := H.val

theorem exposed (H : ProperFace s) : IsExposed ℝ (convexHull ℝ s) H.carrier := H.property.1

theorem nonempty (H : ProperFace s) : H.carrier.Nonempty := H.property.2.1

theorem proper (H : ProperFace s) : H.carrier ≠ convexHull ℝ s := H.property.2.2

theorem ext_carrier {F H : ProperFace s} (h : F.carrier = H.carrier) : F = H := Subtype.ext h

noncomputable instance [Finite s] : Fintype (ProperFace s) :=
  (show {F : Set Space | IsExposed ℝ (convexHull ℝ s) F ∧ F.Nonempty ∧ F ≠ convexHull ℝ s}.Finite
    from (finite_exposed s.toFinite).subset fun _ h ↦ h.1).fintype

end ProperFace

variable {s : Set Space}

noncomputable def faceDim (H : ProperFace s) : ℕ := affineDim H.carrier

theorem faceDim_cases (H : ProperFace s) : faceDim H = 0 ∨ faceDim H = 1 ∨ faceDim H = 2 := by
  have h := exposed_affineDim_lt H.exposed H.nonempty H.proper
  have hd := affineDim_le_ambient (convexHull ℝ s)
  rw [finrank_euclideanSpace_fin] at hd
  unfold faceDim
  omega

noncomputable def faceWeight (H : ProperFace s) : ℤ := (-1 : ℤ) ^ faceDim H

variable [Finite s]

theorem faceCompact (H : ProperFace s) : IsCompact H.carrier := by
  rw [exposed_eq_generated H.exposed]
  exact (s.toFinite.inter_of_left _).isCompact_convexHull (𝕜 := ℝ)

noncomputable def faceData (H : ProperFace s) : ClosedFaceData Space where
  carrier := H.carrier
  nonempty := H.nonempty
  closed := (faceCompact H).isClosed
  convex := H.exposed.convex (convex_convexHull _ _)

noncomputable def faceFoot (H : ProperFace s) : Space → Space := (faceData H).foot

theorem faceFoot_continuous (H : ProperFace s) : Continuous (faceFoot H) :=
  (faceData H).foot_continuous

def activeFace (y : Space) (H : ProperFace s) : Prop :=
  strictNormal (convexHull ℝ s) y (faceFoot H y) ∧
    H.carrier = leastFace (convexHull ℝ s) (faceFoot H y)

noncomputable def activeWeight (y : Space) (H : ProperFace s) : ℤ :=
  if activeFace y H then faceWeight H else 0

theorem strict_fiber_token_identity {y z : Space} (hz : strictNormal (convexHull ℝ s) y z) :
    (∑ H : ProperFace s with faceFoot H y = z, activeWeight y H) =
      ∑ H : ProperFace s with faceFoot H y = z, faceWeight H := by
  apply Finset.sum_congr rfl
  intro H hH
  have h := (Finset.mem_filter.mp hH).2
  have hA : activeFace y H := by
    unfold activeFace
    rw [h]
    exact ⟨hz, (strict_receives_iff hz (faceData H) H.exposed).mp h⟩
  simp [activeWeight, hA]

theorem faceFoot_injective_on_active (y : Space) :
    InjOn (fun H : ProperFace s ↦ faceFoot H y) {H | activeFace y H} := by
  intro H hH F hF he
  exact ProperFace.ext_carrier (hH.2.trans ((congrArg (leastFace _ ) he).trans hF.2.symm))

noncomputable def strictFaceCount (y : Space) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun H : ProperFace s ↦ activeFace y H ∧ faceDim H = k).card

theorem sum_activeWeight_eq_counts (y : Space) :
    (∑ H : ProperFace s, activeWeight y H) =
      (strictFaceCount (s := s) y 2 : ℤ) - strictFaceCount (s := s) y 1 + strictFaceCount (s := s) y 0 := by
  simp only [strictFaceCount, ← Finset.sum_boole, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  rcases faceDim_cases H with h | h | h <;> by_cases ha : activeFace y H <;>
    simp [activeWeight, faceWeight, ha, h]

theorem activeFace_card (y : Space) :
    (Finset.univ.filter fun H : ProperFace s ↦ activeFace y H).card =
      strictFaceCount (s := s) y 2 + strictFaceCount (s := s) y 1 + strictFaceCount (s := s) y 0 := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, strictFaceCount, ← Finset.sum_boole, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  rcases faceDim_cases H with h | h | h <;> by_cases ha : activeFace y H <;> simp [ha, h]

theorem ten_normals_of_strict_count (y : Space)
    (h : 10 ≤ strictFaceCount (s := s) y 2 + strictFaceCount (s := s) y 1 + strictFaceCount (s := s) y 0) :
    ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i) := by
  let T := Finset.univ.filter fun H : ProperFace s ↦ activeFace y H
  have ht : 10 ≤ Fintype.card T := by rw [Fintype.card_coe, activeFace_card]; exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 10) (β := T) (by simpa using ht)
  have ha (a : T) : activeFace y a.val := (Finset.mem_filter.mp a.property).2
  let b : T ↪ Space := ⟨fun a ↦ faceFoot a.val y, fun a a' he ↦
    Subtype.ext (faceFoot_injective_on_active y (ha a) (ha a') he)⟩
  exact ⟨e.trans b, fun i ↦ (ha (e i)).1.1⟩



theorem face_sum_mass (A : Set (Set Space))
    (hA : ∀ F ∈ A, IsExposed ℝ (convexHull ℝ s) F ∧ F.Nonempty ∧ F ≠ convexHull ℝ s) :
    (∑ H : ProperFace s with H.carrier ∈ A, faceWeight H) = familyMass A := by
  have ha := (finite_exposed s.toFinite).subset fun F h ↦ (hA F h).1
  rw [familyMass_eq_sum ha]
  apply Finset.sum_bij (fun H _ ↦ H.carrier)
  · exact fun H h ↦ ha.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ he ↦ ProperFace.ext_carrier he
  · intro F hF
    have h := ha.mem_toFinset.mp hF
    exact ⟨⟨F,hA F h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  · intro F _
    simp [augmentedWeight,F.nonempty,faceDim,faceWeight]

theorem proper_face_excludes_interior {F P : Set Space} (he : IsExposed ℝ P F) (hp : F ≠ P)
    {z : Space} (hz : z ∈ F) : z ∉ interior P := by
  intro hi
  obtain ⟨f,h⟩ := he ⟨z,hz⟩
  change F = f.toExposed P at h
  have hmax := (h ▸ hz : z ∈ f.toExposed _).2
  have hloc := (show IsMaxOn f P z from hmax).isLocalMax (mem_interior_iff_mem_nhds.mp hi)
  have heq := hloc.hasFDerivAt_eq_zero f.hasFDerivAt
  exact hp (Subset.antisymm he.subset (fun x hx ↦ h.symm ▸ ⟨hx,fun a _ ↦ by simp [heq]⟩))

theorem strictNormal_of_strictOutside {y z : Space} (hz : z ∈ convexHull ℝ s) (hne : z ≠ y)
    (hl : ∀ x ∈ leastFace (convexHull ℝ s) z, ⟪y-z,x-z⟫ = 0)
    (h : strictOutside s (leastFace (convexHull ℝ s) z) (innerSL ℝ (y-z)) (⟪y-z,z⟫)) :
    strictNormal (convexHull ℝ s) y z := by
  let P := convexHull ℝ s
  let D := leastFace P z
  let g := innerSL ℝ (z-y)
  have rev : z-y = -(y-z) := by abel
  have delta (x : Space) : g x - g z = -⟪y-z,x-z⟫ := by
    change ⟪z-y,x⟫ - ⟪z-y,z⟫ = _
    rw [← inner_sub_right,rev,inner_neg_left]
  have hneg (x) (hx : x ∈ s) (hn : x ∉ D) : g x < g z := by
    have hh := h x hx hn
    change ⟪y-z,z⟫ < ⟪y-z,x⟫ at hh
    have hd := delta x
    rw [inner_sub_right] at hd
    linarith
  have hb : P ⊆ {x | g x ≤ g z} := by
    apply convexHull_min _ (convex_halfSpace_le g.toLinearMap.isLinear _)
    intro x hx
    by_cases hm : x ∈ D
    · exact sub_nonpos.mp (by rw [delta,hl x hm]; simp)
    · exact (hneg x hx hm).le
  have hD := leastFace_exposed s.toFinite hz
  have he : D = g.toExposed P := by
    apply Subset.antisymm
    · intro x hx
      have hh := delta x
      rw [hl _ hx,neg_zero,sub_eq_zero] at hh
      exact ⟨hD.subset hx,fun a ha ↦ (hb ha).trans hh.ge⟩
    · rw [exposed_eq_generated (ContinuousLinearMap.toExposed.isExposed (l := g) (A := convexHull ℝ s))]
      apply convexHull_min _ (hD.convex (convex_convexHull _ _))
      rintro x ⟨hx,hg⟩
      by_contra hn
      exact (hneg _ hx hn).not_ge (hg.2 _ hz)
  exact ⟨⟨hz,hne,fun x hx ↦ by rw [inner_sub_right]; exact sub_nonpos.mpr (hb hx)⟩,he⟩

theorem pointwise_token_identity {y : Space} (hy : y ∈ interior (convexHull ℝ s)) (z : Space) :
    (∑ H : ProperFace s with faceFoot H y = z, activeWeight y H) =
      ∑ H : ProperFace s with faceFoot H y = z, faceWeight H := by
  by_cases hst : strictNormal (convexHull ℝ s) y z
  · exact strict_fiber_token_identity hst
  have ha : (∑ H : ProperFace s with faceFoot H y = z, activeWeight y H) = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    have he := (Finset.mem_filter.mp hF).2
    exact if_neg (fun h ↦ hst (he ▸ h.1))
  rw [ha]
  symm
  by_cases hrec : ∃ H : ProperFace s, faceFoot H y = z
  case neg =>
    exact Finset.sum_eq_zero fun H h ↦ (hrec ⟨H,(Finset.mem_filter.mp h).2⟩).elim
  obtain ⟨H,he⟩ := hrec
  let P := convexHull ℝ s
  let D := leastFace P z
  let f := innerSL ℝ (y-z)
  have hzH : z ∈ H.carrier := he ▸ (faceData H).foot_mem y
  have hz := H.exposed.subset hzH
  have hne : z ≠ y := fun e ↦ proper_face_excludes_interior H.exposed H.proper hzH (e.symm ▸ hy)
  have hzD : z ∈ D := mem_leastFace P z
  have hD := leastFace_exposed s.toFinite hz
  have hl := token_orthogonal s.toFinite (faceData H) H.exposed y
  change ∀ x ∈ leastFace P (faceFoot H y), ⟪y-faceFoot H y,x-faceFoot H y⟫ = 0 at hl
  rw [he] at hl
  have eQ (x : Space) : f x - f z = ⟪y-z,x-z⟫ := (inner_sub_right (𝕜 := ℝ) (y-z) x z).symm
  have hlevel (x) (hx : x ∈ D) : f x = f z := sub_eq_zero.mp ((eQ x).trans (hl x hx))
  have habove : ∃ x ∈ P, f z < f x :=
    ⟨y,interior_subset hy,sub_pos.mp ((eQ y).symm ▸ real_inner_self_pos.mpr (sub_ne_zero.mpr hne.symm))⟩
  let A := lowerFaces P D f (f z)
  have htest (F : ProperFace s) : faceFoot F y = z ↔ F.carrier ∈ A := by
    rw [faceFoot,(faceData F).foot_eq_iff]
    refine ⟨fun ⟨hzF,hw⟩ ↦ ⟨F.exposed,F.proper,leastFace_subset F.exposed hzF,fun x hx ↦
      sub_nonpos.mp ((eQ x).symm ▸ hw x hx)⟩,fun h ↦ ⟨h.2.2.1 hzD,fun x hx ↦
      eQ x ▸ sub_nonpos.mpr (h.2.2.2 x hx)⟩⟩
  simp_rw [htest]
  rw [face_sum_mass A (fun F h ↦ ⟨h.1,⟨z,h.2.2.1 hzD⟩,h.2.1⟩)]
  exact (lower_mass_at_face s.toFinite hD ⟨z,hzD⟩ f (f z) hlevel habove).trans
    (if_neg (fun h ↦ hst (strictNormal_of_strictOutside hz hne hl h)))

end OMA.TenNormals

/-! ## The global Euler identity -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

theorem full_polygon_mass {s : Set Space} (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 2)
    (f : StrongDual ℝ Space) (c : ℝ) (hall : ∀ x ∈ convexHull ℝ s, f x ≤ c) :
    familyMass (lowerFaces (convexHull ℝ s) ∅ f c) = -1 := by
  let P := convexHull ℝ s
  have hn := vertices_nonempty_of_dim_pos hs (by omega)
  have he : markedEdges P f c = polygonEdges P := Subset.antisymm (fun _ he ↦ he.1)
    (fun E he ↦ ⟨he,fun x hx ↦ hall _ (he.1.subset hx)⟩)
  have hv : markedVertices P f c = polygonVertices P := Subset.antisymm (fun _ hv ↦ hv.1)
    (fun x hx ↦ ⟨hx,hall _ (extremePoints_subset hx)⟩)
  have hprop : ∀ F ∈ ((fun x : Space ↦ ({x} : Set Space)) '' markedVertices P f c) ∪ markedEdges P f c,
      F ≠ P := by
    rintro _ (⟨v,_,rfl⟩ | he) h
    · have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v))
      exact (by omega : (0 : ℕ) ≠ 2) (h0.symm.trans ((congrArg affineDim h).trans hd))
    · exact (by decide : (1 : ℕ) ≠ 2) (he.1.2.symm.trans ((congrArg affineDim h).trans hd))
  rw [polygon_low_mass hs hd.le f c (hn.mono extremePoints_subset) hprop]
  change -1 + ((markedVertices P f c).ncard : ℤ) - (markedEdges P f c).ncard = _
  rw [he,hv,polygon_edges_eq_vertices hs hd]
  ring

theorem affineDim_full {s : Set Space} (hn : (interior (convexHull ℝ s)).Nonempty) :
    affineDim (convexHull ℝ s) = 3 := by
  unfold affineDim
  rw [affineSpan_convexHull,affineSpan_eq_top_of_nonempty_interior hn,AffineSubspace.direction_top,
    finrank_top,finrank_euclideanSpace_fin]

theorem maximizing_vertex {s F : Set Space} (hs : s.Finite) (hF : IsExposed ℝ (convexHull ℝ s) F)
    (hn : F.Nonempty) (f : StrongDual ℝ Space) :
    ∃ v ∈ F ∩ polygonVertices (convexHull ℝ s), ∀ x ∈ F, f x ≤ f v := by
  have hgen := exposed_eq_generated hF
  have hfin := hs.inter_of_left F
  have he : convexHull ℝ (F.extremePoints ℝ) = F := by
    conv => lhs; arg 2; arg 2; rw [hgen]
    exact (finite_hull_extreme_generators hfin).2.trans hgen.symm
  have hn' := (hF.isCompact (hs.isCompact_convexHull (𝕜 := ℝ))).extremePoints_nonempty hn
  have hf : (F.extremePoints ℝ).Finite := by
    rw [hgen]
    exact (finite_hull_extreme_generators hfin).1
  obtain ⟨v,hv,hm⟩ := Set.exists_max_image (F.extremePoints ℝ) f hf hn'
  refine ⟨v,⟨extremePoints_subset hv,hF.isExtreme.extremePoints_subset_extremePoints hv⟩,?_⟩
  exact fun x hx ↦ convexHull_min hm (convex_halfSpace_le f.toLinearMap.isLinear _) (he.symm ▸ hx)

/-- Assign each face to its unique highest vertex. Only the two global extrema contribute. -/
theorem euler_proper_faces {s : Set Space} [Finite s] (hn : (interior (convexHull ℝ s)).Nonempty) :
    (∑ H : ProperFace s, faceWeight H) = 2 := by
  let P := convexHull ℝ s
  let V := polygonVertices P
  have hs := s.toFinite
  have hd : affineDim P = 3 := affineDim_full hn
  have vfin : V.Finite := finite_vertices hs
  have vne : V.Nonempty := vertices_nonempty_of_dim_pos hs (by change 0 < affineDim P; omega)
  obtain ⟨g,hi⟩ := finite_injective_height hs
  have hiV : InjOn g V := hi.mono extremePoints_convexHull_subset
  obtain ⟨lo,hlo,hmin⟩ := Set.exists_min_image V g vfin vne
  obtain ⟨up,hup,hmax⟩ := Set.exists_max_image V g vfin vne
  have hg : convexHull ℝ V = P := (finite_hull_extreme_generators hs).2
  have minP : ∀ x ∈ P, g lo ≤ g x := fun x hx ↦ convexHull_min hmin
    (convex_halfSpace_ge g.toLinearMap.isLinear _) (hg.symm ▸ hx)
  have maxP : ∀ x ∈ P, g x ≤ g up := fun x hx ↦ convexHull_min hmax
    (convex_halfSpace_le g.toLinearMap.isLinear _) (hg.symm ▸ hx)
  have hne : lo ≠ up := by
    rintro rfl
    have hsub : V.Subsingleton := fun x hx y hy ↦ hiV hx hy
      ((le_antisymm (hmax _ hx) (hmin _ hx)).trans (le_antisymm (hmax _ hy) (hmin _ hy)).symm)
    rw [hsub.eq_singleton_of_mem hlo,convexHull_singleton] at hg
    have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := lo))
    rw [← hg,h0] at hd
    contradiction
  let top (F : ProperFace s) := (maximizing_vertex hs F.exposed F.nonempty g).choose
  have htop (F : ProperFace s) : top F ∈ F.carrier ∩ V ∧ ∀ x ∈ F.carrier, g x ≤ g (top F) :=
    (maximizing_vertex hs F.exposed F.nonempty g).choose_spec
  let A (v : Space) := lowerFaces P {v} g (g v)
  have hfib (v : Space) (hv : v ∈ V) :
      (∑ H : ProperFace s with top H = v, faceWeight H) = familyMass (A v) := by
    have he (H : ProperFace s) : top H = v ↔ H.carrier ∈ A v := by
      obtain ⟨⟨htf,htv⟩,hh⟩ := htop H
      refine ⟨fun h ↦ ⟨H.exposed,H.proper,singleton_subset_iff.mpr (h ▸ htf),h ▸ hh⟩,fun h ↦ ?_⟩
      exact hiV htv hv (le_antisymm (h.2.2.2 _ htf) (hh _ (h.2.2.1 rfl)))
    simp_rw [he]
    exact face_sum_mass _ (fun F h ↦ ⟨h.1,⟨v,h.2.2.1 rfl⟩,h.2.1⟩)
  have hmass (v : Space) (hv : v ∈ V) : familyMass (A v) =
      (if v = lo then 1 else 0) + (if v = up then 1 else 0) := by
    have hv' := (finite_vertex_iff_exposed hs).mp hv
    by_cases h : v = up
    · subst v
      rw [if_neg hne.symm,if_pos rfl,zero_add]
      have ht : vertexFaceTrace s up {up} ∅ := fun _ _ he ↦ iff_of_false he id
      have dm := vertexSection_dim hv' (by change 0 < affineDim P; omega)
      have hdQ : affineDim (vertexSection s up) = 2 := by change affineDim P = _ at dm; omega
      have hR : (sectionGenerators s up).Finite := (hs.sdiff (t := {up})).image _
      have hall : vertexFaceTrace s up P (vertexSection s up) := fun x hx he ↦
        iff_of_true (subset_convexHull ℝ s hx) (radialPoint_mem hx he)
      have hm := (trace_halfspace hv' (IsExposed.refl _) (IsExposed.refl _) hall g).mp maxP
      have hdes := vertex_mass_descent hs hv' hv' (mem_singleton up) isExposed_empty ht g
      rw [vertexSection_eq] at hdQ hm hdes
      rw [full_polygon_mass hR hdQ g 0 hm] at hdes
      exact hdes.trans (by decide)
    · have habove : g v < g up := lt_of_le_of_ne (hmax v hv) (fun e ↦ h (hiV hv hup e))
      have hh := lower_mass_at_face hs hv' (singleton_nonempty v) g (g v)
        (fun x hx ↦ congrArg g (mem_singleton_iff.mp hx)) ⟨up,extremePoints_subset hup,habove⟩
      have hstrict : strictOutside s {v} g (g v) ↔ v = lo := by
        constructor
        · intro hh
          by_contra he
          exact (hh lo (extremePoints_convexHull_subset hlo) (Ne.symm he)).not_ge (hmin v hv)
        · rintro rfl x hx hne
          exact lt_of_le_of_ne (minP _ (subset_convexHull ℝ _ hx))
            (fun he ↦ hne (hi hx (extremePoints_convexHull_subset hv) he.symm))
      rw [hstrict] at hh
      have hw : augmentedWeight {v} = 1 := by
        simp [augmentedWeight,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v))]
      rw [hw] at hh
      rw [if_neg h,add_zero]
      by_cases hl : v = lo <;> simpa only [hl,if_pos,if_neg] using hh
  calc
    _ = ∑ v ∈ vfin.toFinset, ∑ H : ProperFace s with top H = v, faceWeight H := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      have hfilter : Finset.univ.filter (fun H : ProperFace s ↦ top H ∈ vfin.toFinset) = Finset.univ :=
        Finset.filter_true_of_mem (fun H _ ↦ vfin.mem_toFinset.mpr (htop H).1.2)
      rw [hfilter]
    _ = ∑ v ∈ vfin.toFinset, ((if v = lo then 1 else 0 : ℤ) + (if v = up then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (hfib v (vfin.mem_toFinset.mp hv)).trans (hmass v (vfin.mem_toFinset.mp hv))
    _ = 2 := by simp [Finset.sum_add_distrib,hlo,hup]

theorem strict_face_count {s : Set Space} [Finite s] {y : Space} (hy : y ∈ interior (convexHull ℝ s)) :
    (∑ H : ProperFace s, activeWeight y H) = 2 := by
  let p (H : ProperFace s) := faceFoot H y
  let A := Finset.univ.image p
  have sum_fibers (g : ProperFace s → ℤ) :
      (∑ z ∈ A, ∑ H : ProperFace s with p H = z, g H) = ∑ H, g H := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp [A]
  rw [← sum_fibers _,← euler_proper_faces ⟨y,hy⟩,← sum_fibers]
  exact Finset.sum_congr rfl fun z _ ↦ pointwise_token_identity hy z

theorem strict_count_relations {s : Set Space} [Finite s] {y : Space} (hy : y ∈ interior (convexHull ℝ s)) :
    let m := strictFaceCount (s := s) y 2
    let e := strictFaceCount (s := s) y 1
    let M := strictFaceCount (s := s) y 0
    ((m : ℤ) - e + M = 2) ∧ m + e + M = 2 + 2 * e ∧ m + e + M = 2 * (m + M) - 2 := by
  have h := (sum_activeWeight_eq_counts (s := s) y).symm.trans (strict_face_count hy)
  exact ⟨h,by omega,by omega⟩

theorem strictNormal_iff_count_ge {s : Set Space} [Finite s] {y : Space} (hy : y ∈ interior (convexHull ℝ s)) :
    let m := strictFaceCount (s := s) y 2
    let e := strictFaceCount (s := s) y 1
    let M := strictFaceCount (s := s) y 0
    (10 ≤ m + e + M ∨ 4 ≤ e ∨ 6 ≤ m + M) → ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i) := by
  intro m e M h
  obtain ⟨_,h1,h2⟩ := strict_count_relations hy
  exact ten_normals_of_strict_count y (by change 10 ≤ m + e + M; change m + e + M = _ at h1 h2; omega)

end OMA.TenNormals

/-! ## Facet and edge incidence -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

variable {s : Set Space} {v u : Space} {D J : Set Space}

noncomputable def unitVectors (T : Set Space) : Set Space := (fun x ↦ ‖x‖⁻¹ • x) '' T

noncomputable def vertexLinkRays (s : Set Space) (v : Space) : Set Space :=
  unitVectors ((vertexSection s v).extremePoints ℝ)

theorem hull_pos_rescale {T : Set Space} (f : Space → ℝ) (hp : ∀ x ∈ T, 0 < f x) :
    ConvexCone.hull ℝ ((fun x ↦ f x • x) '' T) = ConvexCone.hull ℝ T := by
  apply le_antisymm <;> apply ConvexCone.hull_min
  · rintro _ ⟨x, hx, rfl⟩
    exact (ConvexCone.hull ℝ T).smul_mem (hp x hx) (ConvexCone.subset_hull hx)
  · intro x hx
    have hu := ConvexCone.subset_hull (R := ℝ)
      (mem_image_of_mem (fun a ↦ f a • a) hx)
    have h := (ConvexCone.hull ℝ _).smul_mem (inv_pos.mpr (hp x hx)) hu
    simpa [smul_smul, (hp x hx).ne'] using h

theorem cone_hull_convexHull (T : Set Space) :
    ConvexCone.hull ℝ (convexHull ℝ T) = ConvexCone.hull ℝ T := by
  exact le_antisymm (ConvexCone.hull_min (convexHull_min ConvexCone.subset_hull
    (ConvexCone.hull ℝ T).convex)) (ConvexCone.hull_min (fun x hx ↦ ConvexCone.subset_hull (subset_convexHull ℝ T hx)))

theorem cone_full_of_interior {s : Set Space} {v : Space}
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    (interior (ConvexCone.hull ℝ (outgoingVectors s v) : Set Space)).Nonempty := by
  let T := outgoingVectors s v
  let C := ConvexCone.hull ℝ T
  have hT : T.Nonempty := by
    by_contra! h
    have hs : s ⊆ {v} := by
      intro x hx
      by_contra he
      have hm : x - v ∈ T := ⟨x, ⟨hx, he⟩, rfl⟩
      simp [h] at hm
    have hsub := interior_mono (convexHull_mono (𝕜 := ℝ) hs)
    simpa using hn.mono hsub
  obtain ⟨a, ha⟩ := hT
  let t := a - v
  have hC : ∀ x ∈ s, x + t ∈ C := by
    intro x hx
    by_cases he : x = v
    · simpa [t, he] using (ConvexCone.subset_hull ha : a ∈ C)
    · have h := C.add_mem (ConvexCone.subset_hull ha)
          (ConvexCone.subset_hull (show x - v ∈ T from ⟨x, ⟨hx, he⟩, rfl⟩))
      rwa [show x + t = a + (x - v) by dsimp [t]; abel]
  have hsub : convexHull ℝ s ⊆ (fun x ↦ x + t) ⁻¹' (C : Set Space) := by
    apply convexHull_min hC
    change Convex ℝ ((fun x ↦ x + t) ⁻¹' (C : Set Space))
    simpa only [add_comm t] using C.convex.translate_preimage_right t
  have hinside := hn.mono (interior_mono hsub)
  change (interior ((Homeomorph.addRight t) ⁻¹' (C : Set Space))).Nonempty at hinside
  rw [← (Homeomorph.addRight t).preimage_interior] at hinside
  exact hinside.image _ |>.mono (image_preimage_subset _ _)

theorem vertexLinkRays_spec {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty) :
    (vertexLinkRays s v).Finite ∧ (∀ w ∈ vertexLinkRays s v, ‖w‖ = 1) ∧
    (∀ w ∈ vertexLinkRays s v, exposedRay (vertexLinkRays s v) w) ∧
    0 ∉ convexHull ℝ (vertexLinkRays s v) ∧
    ConvexCone.hull ℝ (vertexLinkRays s v) = ConvexCone.hull ℝ (outgoingVectors s v) ∧
    (interior (ConvexCone.hull ℝ (vertexLinkRays s v) : Set Space)).Nonempty := by
  let T := outgoingVectors s v
  let l := vertexForm s v
  let R := normalizedSection l T
  let V := (convexHull ℝ R).extremePoints ℝ
  have hr : R.Finite := ((hs.sdiff (t := {v})).image _).image _
  obtain ⟨hV, hgen⟩ := finite_hull_extreme_generators hr
  have hp := vertexForm_pos hv
  have hlevel (x) (hx : x ∈ V) : l x = 1 := by
    obtain ⟨w, hw, rfl⟩ := extremePoints_convexHull_subset hx
    simp [map_smul, l, (hp w hw).ne']
  have hnorm (x) (hx : x ∈ V) : 0 < ‖x‖ := norm_pos_iff.mpr fun he ↦ by
    simpa [he] using hlevel x hx
  have hcone : ConvexCone.hull ℝ (unitVectors V) = ConvexCone.hull ℝ T := by
    calc
      _ = ConvexCone.hull ℝ V := hull_pos_rescale _ (fun x hx ↦ inv_pos.mpr (hnorm x hx))
      _ = ConvexCone.hull ℝ R := by rw [← cone_hull_convexHull V, hgen, cone_hull_convexHull]
      _ = ConvexCone.hull ℝ T := hull_pos_rescale _ (fun x hx ↦ inv_pos.mpr (hp x hx))
  change (unitVectors V).Finite ∧ _
  refine ⟨hV.image _, ?_, ?_, ?_, hcone, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [norm_smul, (hnorm x hx).ne']
  · rintro _ ⟨x, hx, rfl⟩
    have hout := ((convex_convexHull ℝ R).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
    have hnmem : x ∉ convexHull ℝ (V \ {x}) := fun h ↦ hout
      (convexHull_mono (sdiff_subset_sdiff_left extremePoints_subset) h)
    obtain ⟨f, c, hfx, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((hV.sdiff (t := {x})).isCompact_convexHull (𝕜 := ℝ)).isClosed hnmem
    let g := f - f x • l
    have ev (z : Space) (hz : z ∈ V) : g z = f z - f x := by simp [g, hlevel z hz]
    refine ⟨g, ?_, ?_⟩
    · rw [map_smul, ev x hx, sub_self, smul_zero]
    · rintro _ ⟨z, hz, rfl⟩ hne
      have hzx : z ≠ x := fun he ↦ hne (he ▸ rfl)
      have hm := hf z (subset_convexHull ℝ _ ⟨hz, hzx⟩)
      rw [map_smul, ev z hz, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (hnorm z hz)) (sub_pos.mpr (hfx.trans hm))
  · have hh : convexHull ℝ (unitVectors V) ⊆ {w | 0 < l w} := by
      apply convexHull_min _ (convex_halfSpace_gt l.toLinearMap.isLinear 0)
      rintro _ ⟨x, hx, rfl⟩
      change 0 < l (‖x‖⁻¹ • x)
      simp [map_smul, hlevel x hx, hnorm x hx]
    intro h
    simpa using (hh h : 0 < l 0)
  · rw [show vertexLinkRays s v = unitVectors V from rfl, hcone]
    exact cone_full_of_interior hn

theorem finite_vertex_figure_section (hs : s.Finite) (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    (sectionGenerators s v).Finite ∧ (∀ r ∈ sectionGenerators s v, vertexForm s v r = 1) ∧
    {x ∈ ConvexCone.hull ℝ (outgoingVectors s v) | vertexForm s v x = 1} = vertexSection s v := by
  refine ⟨(hs.sdiff (t := {v})).image _,?_,cone_slice _ (vertexForm_pos hv)⟩
  rintro _ ⟨x,⟨hx,he⟩,rfl⟩
  exact radialPoint_level hv hx he

def facetsOver (P D : Set Space) := {F | IsExposed ℝ P F ∧ affineDim F = 2 ∧ D ⊆ F}

noncomputable def facetSectionEdgeEquiv (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hD : IsExposed ℝ (convexHull ℝ s) D) (hvD : v ∈ D)
    (hJ : IsExposed ℝ (vertexSection s v) J) (ht : vertexFaceTrace s v D J) :
    facetsOver (convexHull ℝ s) D ≃ {B ∈ polygonEdges (vertexSection s v) | J ⊆ B} := by
  let X := {F : Set Space // IsExposed ℝ (convexHull ℝ s) F ∧ v ∈ F}
  let Y := {B : Set Space // IsExposed ℝ (vertexSection s v) B}
  let iso := vertexSectionOrderIso s v hv
  let A := facetsOver (convexHull ℝ s) D
  let C := {B ∈ polygonEdges (vertexSection s v) | J ⊆ B}
  have spec (F : X) : vertexFaceTrace s v F.val (iso F).val :=
    (vertexFaceTrace_down hv F.property.1 F.property.2).choose_spec.2
  have pred {F : X} {B : Y} (h : vertexFaceTrace s v F.val B.val) : F.val ∈ A ↔ B.val ∈ C := by
    have hin := trace_inclusion hD F.property.1 F.property.2 hJ B.property ht h
    constructor
    · rintro ⟨_,hd,hsub⟩
      have hn := trace_nonempty_of_dim_pos hv F.property.1 F.property.2 B.property h (by omega)
      have := vertexSection_rank_shift hv F.property.1 F.property.2 B.property h hn
      exact ⟨⟨B.property,by omega⟩,hin.mp hsub⟩
    · rintro ⟨⟨_,hd⟩,hsub⟩
      have hn : B.val.Nonempty := by
        by_contra! hh
        have h0 := affineDim_eq_zero_iff.mpr (hh ▸ subsingleton_empty : B.val.Subsingleton)
        omega
      have := vertexSection_rank_shift hv F.property.1 F.property.2 B.property h hn
      exact ⟨F.property.1,by omega,hin.mpr hsub⟩
  let pack (F : A) : X := ⟨F.val,F.property.1,F.property.2.2 hvD⟩
  let pack' (B : C) : Y := ⟨B.val,B.property.1.1⟩
  have spec' (B : Y) : vertexFaceTrace s v (iso.symm B).val B.val := by simpa using spec (iso.symm B)
  exact {
    toFun F := ⟨_,(pred (spec (pack F))).mp F.property⟩
    invFun B := ⟨_,(pred (spec' (pack' B))).mpr B.property⟩
    left_inv F := Subtype.ext (congrArg (fun x : X ↦ x.val) (iso.symm_apply_apply (pack F)))
    right_inv B := Subtype.ext (congrArg (fun b : Y ↦ b.val) (iso.apply_symm_apply (pack' B))) }

noncomputable def incidentFacetSectionEdgeEquiv (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    facetsOver (convexHull ℝ s) {v} ≃ polygonEdges (vertexSection s v) := by
  have ht : vertexFaceTrace s v {v} ∅ := fun _ _ he ↦ iff_of_false he id
  have e := facetSectionEdgeEquiv hv hv (mem_singleton v) isExposed_empty ht
  exact e.trans (Equiv.setCongr (by ext; simp))

theorem edge_two_facets (hs : s.Finite) (hd : affineDim (convexHull ℝ s) = 3)
    {E : Set Space} (he : E ∈ polygonEdges (convexHull ℝ s)) :
    (facetsOver (convexHull ℝ s) E).ncard = 2 := by
  obtain ⟨a,b,_,_,hp⟩ := affineDim_one_vertices hs he
  have ha := hp.symm ▸ mem_insert a {b}
  have hv := (finite_vertex_iff_exposed hs).mp ha.2
  obtain ⟨J,hJ,ht⟩ := vertexFaceTrace_down hv he.1 ha.1
  have hdE := he.2
  have hn := trace_nonempty_of_dim_pos hv he.1 ha.1 hJ ht (by omega)
  have := vertexSection_rank_shift hv he.1 ha.1 hJ ht hn
  obtain ⟨u,hu⟩ := hn
  have hj := (affineDim_eq_zero_iff.mp (show affineDim J = 0 by omega)).eq_singleton_of_mem hu
  subst J
  have equiv := facetSectionEdgeEquiv hv he.1 ha.1 hJ ht
  have heq : {B ∈ polygonEdges (vertexSection s a) | {u} ⊆ B} = incidentEdges (vertexSection s a) u := by
    ext B
    exact and_congr_right fun _ ↦ singleton_subset_iff
  have eqn := ncard_congr' equiv
  rw [heq] at eqn
  have dm := vertexSection_dim hv (by omega)
  have dh : affineDim (vertexSection s a) = 2 := by omega
  have hh := hJ.isExtreme.mem_extremePoints
  rw [vertexSection_eq] at eqn dh hh
  exact eqn.trans (polygon_vertex_degree_two ((hs.sdiff (t := {a})).image _) dh hh)

theorem normalized_radialPoint (hv : IsExposed ℝ (convexHull ℝ s) {v}) {x : Space}
    (hx : x ∈ s) (hne : x ≠ v) :
    ‖radialPoint s v x‖⁻¹ • radialPoint s v x = ‖x-v‖⁻¹ • (x-v) := by
  have hp := vertexForm_pos hv (x-v) ⟨x,⟨hx,hne⟩,rfl⟩
  rw [radialPoint,norm_smul,smul_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  congr 1
  field_simp

theorem vertexLinkRays_eq_edges (hs : s.Finite) (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    vertexLinkRays s v = {w | ∃ E ∈ incidentEdges (convexHull ℝ s) v,
      ∃ x ∈ E ∩ polygonVertices (convexHull ℝ s), x ≠ v ∧ w = ‖x-v‖⁻¹ • (x-v)} := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hps : IsExposed ℝ (vertexSection s v) {p} := by
      rw [vertexSection_eq] at hp ⊢
      exact (finite_vertex_iff_exposed ((hs.sdiff (t := {v})).image _)).mp hp
    obtain ⟨F,hF,hvF,ht⟩ := vertexFaceTrace_up hv hps
    have hdim := vertexSection_rank_shift hv hF hvF hps ht (singleton_nonempty p)
    have h0 := affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := p))
    have hed : F ∈ polygonEdges (convexHull ℝ s) := ⟨hF,by omega⟩
    obtain ⟨a,b,hab,_,hep⟩ := affineDim_one_vertices hs hed
    have ha := hep.symm ▸ mem_insert a {b}
    have hb := hep.symm ▸ mem_insert_of_mem a (mem_singleton b)
    have hn : ∃ x ∈ F ∩ polygonVertices (convexHull ℝ s), x ≠ v := by
      by_cases h : a = v
      · exact ⟨b,hb,h ▸ hab.symm⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨x,hx,hne⟩ := hn
    have hxs := extremePoints_convexHull_subset hx.2
    have he := mem_singleton_iff.mp ((ht _ hxs hne).mp hx.1)
    exact ⟨F,⟨hed,hvF⟩,x,hx,hne,he ▸ normalized_radialPoint hv hxs hne⟩
  · rintro ⟨F,⟨hF,hvF⟩,x,hx,hne,rfl⟩
    obtain ⟨B,hB,ht⟩ := vertexFaceTrace_down hv hF.1 hvF
    have hxs := extremePoints_convexHull_subset hx.2
    have hmem := (ht x hxs hne).mp hx.1
    have hn : B.Nonempty := ⟨_,hmem⟩
    have hdim := vertexSection_rank_shift hv hF.1 hvF hB ht hn
    have hd := hF.2
    have he := (affineDim_eq_zero_iff.mp (show affineDim B = 0 by omega)).eq_singleton_of_mem hmem
    exact ⟨_,(he ▸ hB : IsExposed ℝ (vertexSection s v) {_}).isExtreme.mem_extremePoints,
      normalized_radialPoint hv hxs hne⟩

end OMA.TenNormals

/-! ## Counting distinct strict bases -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

variable {s : Set Space} [Finite s]

noncomputable def strictBasesEquiv {y : Space} (hy : y ∈ convexHull ℝ s) :
    {H : ProperFace s // activeFace y H} ≃ {z : Space // strictNormal (convexHull ℝ s) y z} := by
  let f (H : {H : ProperFace s // activeFace y H}) : {z : Space // strictNormal (convexHull ℝ s) y z} :=
    ⟨faceFoot H.val y,H.property.1⟩
  apply Equiv.ofBijective f
  refine ⟨fun H G he ↦ Subtype.ext (faceFoot_injective_on_active y H.property G.property (congrArg Subtype.val he)),?_⟩
  rintro ⟨z,hz⟩
  let P := convexHull ℝ s
  let D := leastFace P z
  have he := leastFace_exposed s.toFinite hz.1.1
  have hzD : z ∈ D := mem_leastFace P z
  have hp : D ≠ P := by
    intro h
    have hym : y ∈ (innerSL ℝ (z-y)).toExposed P := hz.2 ▸ (h.symm ▸ hy : y ∈ D)
    have hle := hym.2 z hz.1.1
    change ⟪z-y,z⟫ ≤ ⟪z-y,y⟫ at hle
    exact (real_inner_self_pos.mpr (sub_ne_zero.mpr hz.1.2.1)).not_ge
      ((inner_sub_right (𝕜 := ℝ) (z-y) z y).symm ▸ sub_nonpos.mpr hle)
  let H : ProperFace s := ⟨D,he,⟨z,hzD⟩,hp⟩
  have hfoot : faceFoot H y = z := (strict_receives_iff hz (faceData H) he).mpr rfl
  have ha : activeFace y H := by unfold activeFace; rw [hfoot]; exact ⟨hz,rfl⟩
  exact ⟨⟨H,ha⟩,Subtype.ext hfoot⟩

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Classical

variable {s : Set Space} {v : Space}

noncomputable def edgeLinkUnitEquiv (hs : s.Finite) (hv : IsExposed ℝ (convexHull ℝ s) {v}) :
    incidentEdges (convexHull ℝ s) v ≃ vertexLinkRays s v := by
  let V := polygonVertices (vertexSection s v)
  let n (x : V) : vertexLinkRays s v := ⟨‖x.val‖⁻¹ • x.val,x.val,x.property,rfl⟩
  have level (x : V) : vertexForm s v x.val = 1 := vertexSection_level hv _ (extremePoints_subset x.property)
  have nonzero (x : V) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    have := level x
    simp [h] at this
  refine (edgeSectionVertexEquiv hs hv).trans (Equiv.ofBijective n ⟨?_,?_⟩)
  · intro x y he
    have eq : ‖x.val‖⁻¹ • x.val = ‖y.val‖⁻¹ • y.val := congrArg Subtype.val he
    have hlen := congrArg (vertexForm s v) eq
    simp only [map_smul,level,smul_eq_mul,mul_one,inv_inj] at hlen
    rw [← hlen] at eq
    exact Subtype.ext ((smul_right_injective _ (inv_ne_zero (nonzero x))) eq)
  · rintro ⟨w,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem polytope_edge_incidence (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    {F : Set Space} (h : F ∈ polygonEdges (convexHull ℝ s)) :
    (F ∩ polygonVertices (convexHull ℝ s)).ncard = 2 ∧ (facetsOver (convexHull ℝ s) F).ncard = 2 := by
  obtain ⟨a,b,hab,_,he⟩ := affineDim_one_vertices hs h
  exact ⟨he ▸ ncard_pair hab,edge_two_facets hs (affineDim_full hn) h⟩

end OMA.TenNormals

namespace OMA.TenNormals

open scoped RealInnerProductSpace Topology
open Set Filter

def unitSection (C : ProperCone ℝ Space) : Set Space := (C : Set Space) ∩ Metric.sphere 0 1

theorem mem_unitSection {C : ProperCone ℝ Space} {v : Space} :
    v ∈ unitSection C ↔ v ∈ C ∧ ‖v‖ = 1 := by simp [unitSection]

theorem exists_minimum_pair (C : ProperCone ℝ Space) (h : (unitSection C).Nonempty) :
    ∃ n ∈ unitSection C, ∃ m ∈ unitSection C,
      ∀ a ∈ unitSection C, ∀ b ∈ unitSection C, ⟪n, m⟫ ≤ ⟪a, b⟫ := by
  have hc : IsCompact (unitSection C) := (isCompact_sphere _ _).inter_left C.isClosed
  obtain ⟨⟨n, m⟩, ⟨hn, hm⟩, hmin⟩ := (hc.prod hc).exists_isMinOn (h.prod h)
    (f := fun p : Space × Space ↦ ⟪p.1, p.2⟫) (continuous_fst.inner continuous_snd).continuousOn
  exact ⟨n, hn, m, hm, fun a ha b hb ↦ hmin (a := (a, b)) ⟨ha, hb⟩⟩

private theorem homogeneous_minimum {C : ProperCone ℝ Space} {n m : Space}
    (hmin : ∀ a ∈ unitSection C, ⟪n, m⟫ ≤ ⟪a, m⟫) {w : Space} (hw : w ∈ C) :
    ⟪n, m⟫ * ‖w‖ ≤ ⟪w, m⟫ := by
  by_cases hz : w = 0
  · simp [hz]
  have hpos := norm_pos_iff.mpr hz
  have hw' : ‖w‖⁻¹ • w ∈ unitSection C := mem_unitSection.mpr
    ⟨C.smul_mem hw (by positivity), by simp [norm_smul, hpos.ne']⟩
  have h := hmin _ hw'
  rw [real_inner_smul_left, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hpos).mp h

theorem minimum_pair_contact {C : ProperCone ℝ Space} {n m : Space}
    (hn : n ∈ unitSection (ProperCone.innerDual C))
    (hmin : ∀ a ∈ unitSection (ProperCone.innerDual C), ⟪n, m⟫ ≤ ⟪a, m⟫) :
    m - ⟪n, m⟫ • n ∈ C := by
  rw [← ProperCone.innerDual_innerDual C]
  intro v hv
  obtain ⟨hnC, hnorm⟩ := mem_unitSection.mp hn
  let f (t : ℝ) := n + t • v
  have hf : HasDerivAt f v 0 := by
    simpa [f] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add n)
  have hf0 : f 0 = n := by simp [f]
  have hnormD : HasDerivAt (fun t ↦ ‖f t‖) ⟪n, v⟫ 0 := by
    simpa [hf0, hnorm, Real.sqrt_sq (norm_nonneg _)] using
      hf.norm_sq.sqrt (by simp [hf0, hnorm])
  have hip : HasDerivAt (fun t ↦ ⟪f t, m⟫) ⟪v, m⟫ 0 := by
    simpa using hf.inner ℝ (hasDerivAt_const (0 : ℝ) m)
  have h0 : IsMinOn (fun t ↦ ⟪f t, m⟫ - ⟪n, m⟫ * ‖f t‖) (Ici 0) 0 := by
    intro t ht
    have htC : f t ∈ ProperCone.innerDual C := by
      intro u hu
      change 0 ≤ ⟪u, n + t • v⟫
      rw [inner_add_right, real_inner_smul_right]
      exact add_nonneg (hnC hu) (mul_nonneg ht (hv hu))
    simpa [hf0, hnorm] using sub_nonneg.mpr (homogeneous_minimum hmin htC)
  have htang : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Ici _).segment_subset (by simp) (by simp)
  have h := h0.localize.hasFDerivWithinAt_nonneg
    (hip.sub (hnormD.const_mul ⟪n, m⟫)).hasFDerivAt.hasFDerivWithinAt htang
  simpa [inner_sub_right, real_inner_smul_right, real_inner_comm n v] using h


theorem feasible_tilt {G : Set Space} (hG : G.Finite) {n a : Space}
    (hn : n ∈ ProperCone.innerDual G)
    (ha : ∀ u ∈ G, ⟪u, n⟫ = 0 → 0 ≤ ⟪u, a⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, n + t • a ∈ ProperCone.innerDual G := by
  change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃u⦄, u ∈ G → 0 ≤ ⟪u, n + t • a⟫
  suffices hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ G, 0 ≤ ⟪u, n + t • a⟫ from
    hh.mono fun _ h _ hu ↦ h _ hu
  rw [hG.eventually_all]
  intro u hu
  have hnonneg : 0 ≤ ⟪u, n⟫ := hn hu
  rcases hnonneg.eq_or_lt with hz | hp
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    rw [inner_add_right, real_inner_smul_right, ← hz, zero_add]
    exact mul_nonneg (le_of_lt ht) (ha _ hu hz.symm)
  · have hc : Continuous (fun t : ℝ ↦ ⟪u, n + t • a⟫) := by fun_prop
    have hpos : (0 : ℝ) < ⟪u, n + (0 : ℝ) • a⟫ := by simpa using hp
    exact ((continuousAt_const.eventually_lt hc.continuousAt hpos).filter_mono
      nhdsWithin_le_nhds).mono fun _ h ↦ le_of_lt h

private theorem unit_tilt {n a : Space} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1)
    (horth : ⟪n, a⟫ = 0) (t : ℝ) :
    ‖n + t • a‖ = Real.sqrt (1 + t ^ 2) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  rw [norm_add_sq_real, real_inner_smul_right, horth, hn, norm_smul, ha]
  simp [Real.norm_eq_abs, sq_abs]

theorem incompatible_tilts {G : Set Space} (hG : G.Finite) {n m a : Space}
    (hn : n ∈ unitSection (ProperCone.innerDual G)) (hm : m ∈ unitSection (ProperCone.innerDual G))
    (ha : ‖a‖ = 1) (han : ⟪n, a⟫ = 0) (ham : ⟪m, a⟫ = 0) (hc : -1 < ⟪n, m⟫)
    (hmin : ∀ b ∈ unitSection (ProperCone.innerDual G), ∀ d ∈ unitSection (ProperCone.innerDual G),
      ⟪n, m⟫ ≤ ⟪b, d⟫)
    (h1 : ∀ u ∈ G, ⟪u, n⟫ = 0 → 0 ≤ ⟪u, a⟫)
    (h2 : ∀ u ∈ G, ⟪u, m⟫ = 0 → ⟪u, a⟫ ≤ 0) : False := by
  obtain ⟨hnC, hn1⟩ := mem_unitSection.mp hn
  obtain ⟨hmC, hm1⟩ := mem_unitSection.mp hm
  have hf := feasible_tilt hG hnC h1
  have hg := feasible_tilt (a := -a) hG hmC (fun u hu he ↦ by
    simpa using h2 u hu he)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hb, hd⟩ := (hpos.and (hf.and hg)).exists
  change 0 < t at ht
  let k := Real.sqrt (1 + t ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk2 : k ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hu {w : Space} (hw : w ∈ ProperCone.innerDual G) (hwk : ‖w‖ = k) :
      k⁻¹ • w ∈ unitSection (ProperCone.innerDual G) := mem_unitSection.mpr
    ⟨(ProperCone.innerDual G).smul_mem hw (by positivity), by
      simp [norm_smul, hwk, Real.norm_eq_abs, abs_of_pos hk, hk.ne']⟩
  have h := hmin _ (hu hb (unit_tilt hn1 ha han t)) _
    (hu hd (unit_tilt hm1 (by simpa using ha) (by simp [ham]) t))
  have ham' : ⟪a, m⟫ = 0 := by rwa [real_inner_comm]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_neg_right, han, ham', real_inner_self_eq_norm_sq, ha] at h
  field_simp [hk.ne'] at h
  nlinarith [mul_pos (sq_pos_of_pos ht) (show 0 < 1 + ⟪n, m⟫ by linarith),
    congrArg (fun r : ℝ ↦ r * ⟪n, m⟫) hk2]

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped RealInnerProductSpace Topology

theorem three_le_ncard_of_full_link {G : Set Space} (hG : G.Finite)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) : 3 ≤ G.ncard := by
  classical
  let _ := hG.fintype
  let V := Submodule.span ℝ G
  have hc : ConvexCone.hull ℝ G ≤ V.toConvexCone := ConvexCone.hull_min Submodule.subset_span
  have ht := V.eq_top_of_nonempty_interior' (hfull.mono (interior_mono hc))
  have hd := finrank_span_le_card (R := ℝ) G
  change Module.finrank ℝ V ≤ _ at hd
  rw [ht, finrank_top, finrank_euclideanSpace] at hd
  rw [Set.ncard_eq_toFinset_card']
  exact hd

private theorem exposed_contact_tangent_ne {G : Set Space} {u w : Space}
    (hu : exposedRay G u) (hw : w ∈ G) (hne : w ≠ u) : cornerTangent u w ≠ 0 := by
  obtain ⟨l, hlu, hs⟩ := hu
  intro he
  have hh := congrArg l he
  simp [cornerTangent, map_sub, hlu] at hh
  exact (hs w hw hne).ne' hh

theorem skew_nonobtuse_unique {G : Set Space} (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1) (hexp : ∀ w ∈ G, exposedRay G w)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty)
    (hskew : skewLink G) {u v : Space} (hu : u ∈ G) (hv : v ∈ G)
    (hne : u ≠ v) (hU : nonobtuse G u) (hV : nonobtuse G v) :
    ∀ w ∈ G, nonobtuse G w → w = u ∨ w = v := by
  obtain ⟨d, hd, hc⟩ := exists_interior_core hG ⟨u, hu⟩ hpointed hfull
  have hs x (hx : x ∈ G) (ha : nonobtuse G x) := nonobtuse_short hx (hunit _ hx) ha
    (fun _ hw hwx ↦ exposed_contact_tangent_ne (hexp _ hx) hw hwx) hd (hc _ hx)
  intro w hw hW
  exact (hskew d hd w u v (hs _ hw hW) (hs _ hu hU) (hs _ hv hV)).elim Or.inl
    (fun hh ↦ Or.inr (hh.resolve_right hne))

theorem skewLink_classification_of_selectors {G : Set Space} (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hexp : ∀ w ∈ G, exposedRay G w)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty)
    (hskew : skewLink G) {u v : Space} (hu : u ∈ G) (hv : v ∈ G) (hne : u ≠ v)
    (hU : nonobtuse G u) (hV : nonobtuse G v)
    (hcover : ∀ w ∈ G, 0 < ⟪w, u⟫ ∨ 0 < ⟪w, v⟫) :
    ∃ u₁ ∈ G, ∃ u₂ ∈ G,
      u₁ ≠ u₂ ∧ nonobtuse G u₁ ∧ nonobtuse G u₂ ∧
      (∀ w ∈ G, nonobtuse G w → w = u₁ ∨ w = u₂) ∧
      (∀ w ∈ G, 0 < ⟪w, u₁⟫ ∨ 0 < ⟪w, u₂⟫) ∧ ⟪u₁, u₂⟫ < 0 ∧
      (∀ d ∈ ConvexCone.hull ℝ G, (∀ w ∈ G, 0 < ⟪w, d⟫) ↔
        0 < ⟪u₁, d⟫ ∧ 0 < ⟪u₂, d⟫) ∧
      (∀ d ∈ ConvexCone.hull ℝ G, 0 < ⟪d, u₁ + u₂⟫) := by
  have hex : ∃ w ∈ G, w ≠ u ∧ w ≠ v := by
    by_contra! h
    have hs : G ⊆ {u, v} := fun w hw ↦ by
      by_cases he : w = u
      · simp [he]
      · simp [h _ hw he]
    have hb := ncard_le_ncard hs (by simp)
    rw [ncard_pair hne] at hb
    have := three_le_ncard_of_full_link hG hfull
    omega
  obtain ⟨w, hw, hwu, hwv⟩ := hex
  have hang : -1 < ⟪u,v⟫ := by
    have hn : u + v ≠ 0 := by
      intro hz
      have hm := (convex_convexHull ℝ G).midpoint_mem
        (subset_convexHull ℝ G hu) (subset_convexHull ℝ G hv)
      exact hpointed (by simpa [midpoint_eq_smul_add, hz] using hm)
    have h := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [norm_add_sq_real, hunit _ hu, hunit _ hv] at h
    linarith
  exact ⟨u, hu, v, hv, hne, hU, hV,
    skew_nonobtuse_unique hG hunit hexp hpointed hfull hskew hu hv hne hU hV, hcover,
    selectors_obtuse hG hunit hexp hfull hskew hu hv hw hne hwu.symm hwv.symm hU hV hcover,
    fun _ hd ↦ selector_core hu hv (hunit _ hu) (hunit _ hv) hU hV hcover hd,
    fun _ hd ↦ positive_selector_sum hu hv (hunit _ hu) (hunit _ hv) hU hV hang hcover hd⟩

private theorem link_mem_hull_iff {G : Set Space} {x : Space} :
    x ∈ ConvexCone.hull ℝ G ↔ ∃ r : ℝ, 0 < r ∧ ∃ y ∈ convexHull ℝ G, r • y = x := by
  let C := ConvexCone.hull ℝ G
  let K := convexHull ℝ G
  have hK : K ⊆ C := convexHull_min ConvexCone.subset_hull C.convex
  have he : ConvexCone.hull ℝ K = C := le_antisymm (ConvexCone.hull_min hK)
    (ConvexCone.hull_min ((subset_convexHull ℝ G).trans ConvexCone.subset_hull))
  change x ∈ C ↔ _
  rw [← he, ConvexCone.mem_hull_of_convex (convex_convexHull ℝ G)]
  rfl

theorem link_closure_nonzero {G : Set Space} (hG : G.Finite)
    (hpointed : 0 ∉ convexHull ℝ G) {x : Space} (hx : x ≠ 0)
    (hc : x ∈ closure (ConvexCone.hull ℝ G : Set Space)) : x ∈ ConvexCone.hull ℝ G := by
  let f (z : Space) := ‖z‖⁻¹ • z
  have hf {z : Space} (hz : z ≠ 0) : ContinuousAt f z :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
  have hK := (hG.isCompact_convexHull ℝ).image_of_continuousOn
    (f := f) fun z hz ↦ (hf (fun he ↦ hpointed (he ▸ hz))).continuousWithinAt
  have hmem : f x ∈ f '' convexHull ℝ G := by
    have hfc := (hf hx).continuousWithinAt.mem_closure_image hc
    refine hK.isClosed.closure_subset_iff.mpr ?_ hfc
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, y, hy, rfl⟩ := link_mem_hull_iff.mp hz
    refine ⟨y, hy, ?_⟩
    simp [f, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, hr.ne', mul_comm]
  obtain ⟨y, hy, he⟩ := hmem
  have hn := norm_pos_iff.mpr hx
  have hm := norm_pos_iff.mpr (show y ≠ 0 from fun e ↦ hpointed (e ▸ hy))
  refine link_mem_hull_iff.mpr ⟨‖x‖ * ‖y‖⁻¹, mul_pos hn (inv_pos.mpr hm), y, hy, ?_⟩
  simpa [f, smul_smul, hn.ne'] using congrArg (fun z : Space ↦ ‖x‖ • z) he

private theorem dual_on_link {G : Set Space} {n x : Space}
    (hn : n ∈ ProperCone.innerDual G) (hx : x ∈ ConvexCone.hull ℝ G) : 0 ≤ ⟪x,n⟫ := by
  have h : G ⊆ (ProperCone.innerDual ({n} : Set Space) : Set Space) := by
    intro w hw v hv
    change 0 ≤ ⟪v,w⟫
    rw [show v = n from hv, real_inner_comm]
    exact hn hw
  have hh := ConvexCone.hull_min (C := (ProperCone.innerDual ({n} : Set Space)).toPointedCone.toConvexCone) h hx
  rw [real_inner_comm]
  exact hh (mem_singleton n)

theorem minimum_pair_inner_gt_neg_one {G : Set Space}
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty)
    {n m : Space} (hn : n ∈ unitSection (ProperCone.innerDual G))
    (hm : m ∈ unitSection (ProperCone.innerDual G)) : -1 < ⟪n,m⟫ := by
  obtain ⟨hn, hn1⟩ := mem_unitSection.mp hn
  obtain ⟨hm, hm1⟩ := mem_unitSection.mp hm
  obtain ⟨d, hd⟩ := hfull
  have hs {u : Space} (hu : u ∈ ProperCone.innerDual G) (hu1 : ‖u‖ = 1) : 0 < ⟪d,u⟫ :=
    strict_inner_of_interior hd (norm_ne_zero_iff.mp (by rw [hu1]; norm_num))
      (fun _ hx ↦ dual_on_link hu hx)
  have he : n + m ≠ 0 := by
    intro he
    have hh := add_pos (hs hn hn1) (hs hm hm1)
    rw [← inner_add_right, he, inner_zero_right] at hh
    exact hh.false
  have hp := sq_pos_of_pos (norm_pos_iff.mpr he)
  rw [norm_add_sq_real, hn1, hm1] at hp
  linarith

private theorem unit_exposing_normal {G : Set Space} {u v : Space} (hv : v ∈ G)
    (huv : v ≠ u) (hexp : exposedRay G u) :
    ∃ n ∈ unitSection (ProperCone.innerDual G), ⟪u,n⟫ = 0 ∧
      ∀ w ∈ G, w ≠ u → 0 < ⟪w,n⟫ := by
  obtain ⟨l, h0, hl⟩ := hexp
  let p := (InnerProductSpace.toDual ℝ Space).symm l
  have he (w : Space) : ⟪w,p⟫ = l w := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hp : p ≠ 0 := by
    intro hz
    have := hl v hv huv
    rw [← he, hz, inner_zero_right] at this
    exact this.false
  have hp' := norm_pos_iff.mpr hp
  refine ⟨‖p‖⁻¹ • p, mem_unitSection.mpr ⟨?_, by simp [norm_smul, hp'.ne']⟩,
    by simp [real_inner_smul_right, he, h0], fun w hw hwu ↦ ?_⟩
  · intro w hw
    change 0 ≤ ⟪w, ‖p‖⁻¹ • p⟫
    rw [real_inner_smul_right, he]
    by_cases hw' : w = u
    · simp [hw', h0]
    · exact (mul_pos (inv_pos.mpr hp') (hl _ hw hw')).le
  · rw [real_inner_smul_right, he]
    exact mul_pos (inv_pos.mpr hp') (hl _ hw hwu)

theorem exists_minimum_link_supports {G : Set Space} (hG : G.Finite)
    (hexp : ∀ w ∈ G, exposedRay G w)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) :
    ∃ n ∈ unitSection (ProperCone.innerDual G), ∃ m ∈ unitSection (ProperCone.innerDual G),
      -1 < ⟪n,m⟫ ∧ ⟪n,m⟫ < 1 ∧
      ∀ b ∈ unitSection (ProperCone.innerDual G), ∀ d ∈ unitSection (ProperCone.innerDual G),
        ⟪n,m⟫ ≤ ⟪b,d⟫ := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard hG).mp
    (by have := three_le_ncard_of_full_link hG hfull; omega)
  obtain ⟨p, hp, hpu, _⟩ := unit_exposing_normal hv huv.symm (hexp _ hu)
  obtain ⟨q, hq, _, hqu⟩ := unit_exposing_normal hu huv (hexp _ hv)
  have hne : p ≠ q := by
    rintro rfl
    exact (hqu _ hu huv).ne' hpu
  obtain ⟨n, hn, m, hm, hmin⟩ := exists_minimum_pair _ ⟨p, hp⟩
  refine ⟨n, hn, m, hm, minimum_pair_inner_gt_neg_one hfull hn hm, (hmin _ hp _ hq).trans_lt ?_, hmin⟩
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, (mem_unitSection.mp hp).2, (mem_unitSection.mp hq).2] at hh
  linarith

theorem minimum_link_contact_mem {G : Set Space} (hG : G.Finite)
    (hpointed : 0 ∉ convexHull ℝ G) (hne : G.Nonempty) {n m : Space}
    (hn : n ∈ unitSection (ProperCone.innerDual G))
    (hm : m ∈ unitSection (ProperCone.innerDual G)) (hlo : -1 < ⟪n,m⟫) (hhi : ⟪n,m⟫ < 1)
    (hmin : ∀ a ∈ unitSection (ProperCone.innerDual G), ⟪n,m⟫ ≤ ⟪a,m⟫) :
    m - ⟪n,m⟫ • n ∈ ConvexCone.hull ℝ G := by
  let H := ConvexCone.hull ℝ G
  let C := H.closure
  have hneC : (C : Set Space).Nonempty := (hne.mono ConvexCone.subset_hull).mono subset_closure
  have hclosed : IsClosed (C : Set Space) := isClosed_closure
  let K : ProperCone ℝ Space := ⟨C.toPointedCone (.of_nonempty_of_isClosed hneC hclosed), hclosed⟩
  have he : ProperCone.innerDual (K : Set Space) = ProperCone.innerDual G := by
    ext z
    constructor
    · exact fun hz w hw ↦ hz (subset_closure (ConvexCone.subset_hull hw))
    · intro hz w hw
      have hh : IsClosed {x : Space | 0 ≤ ⟪x,z⟫} :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      exact closure_minimal (fun x hx ↦ dual_on_link hz hx) hh hw
  have hc : m - ⟪n,m⟫ • n ∈ K := minimum_pair_contact (C := K) (by rwa [he]) (by rwa [he])
  apply link_closure_nonzero hG hpointed _ hc
  intro hz
  have h := congrArg (fun x : Space ↦ ⟪m,x⟫) hz
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (mem_unitSection.mp hm).2, inner_zero_right] at h
  rw [show ⟪m,n⟫ = ⟪n,m⟫ from real_inner_comm _ _] at h
  nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + ⟪n,m⟫ by linarith)]

private theorem complete_orthogonal_pair {n r : Space} (hn : ‖n‖ = 1) (hr : ‖r‖ = 1)
    (hnr : ⟪n,r⟫ = 0) : ∃ a : Space, ‖a‖ = 1 ∧ ⟪n,a⟫ = 0 ∧ ⟪r,a⟫ = 0 ∧
      ∀ w : Space, w = ⟪n,w⟫ • n + ⟪r,w⟫ • r + ⟪a,w⟫ • a := by
  classical
  let V := Submodule.span ℝ ({n,r} : Set Space)
  have hdim : Module.finrank ℝ V ≤ 2 := by
    refine (finrank_span_le_card (R := ℝ) ({n,r} : Set Space)).trans ?_
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hd := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at hd
  obtain ⟨p, hp⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Vᗮ)).mp
    (by omega)
  have hp0 : (p : Space) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  let a := ‖(p : Space)‖⁻¹ • (p : Space)
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, hp0]
  have horth (v : Space) (hv : v ∈ ({n,r} : Set Space)) : ⟪v,a⟫ = 0 := by
    simp [a, real_inner_smul_right,
      V.inner_right_of_mem_orthogonal (Submodule.subset_span hv) p.property]
  have hna := horth n (by simp)
  have hra := horth r (by simp)
  let f : Fin 3 → Space := ![n,r,a]
  have horthon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hn, hr, ha, hnr, hna, hra, inner_eq_zero_symm.mp hnr,
        inner_eq_zero_symm.mp hna, inner_eq_zero_symm.mp hra]
  let b := OrthonormalBasis.mk horthon
    (horthon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [finrank_euclideanSpace])).ge
  refine ⟨a, ha, hna, hra, fun w ↦ ?_⟩
  have he : ⇑b = f := OrthonormalBasis.coe_mk _ _
  simpa [he, f, Fin.sum_univ_three] using (b.sum_repr' w).symm

/-- Coordinates adapted to the two supports of a containing lune. -/
structure LinkLune (G : Set Space) where
  n : Space
  m : Space
  r : Space
  t : Space
  axis : Space
  c : ℝ
  k : ℝ
  hn : n ∈ unitSection (ProperCone.innerDual G)
  hm : m ∈ unitSection (ProperCone.innerDual G)
  c_eq : c = ⟪n,m⟫
  clo : -1 < c
  chi : c < 1
  kpos : 0 < k
  ksquared : k^2 = 1 - c^2
  hmin : ∀ b ∈ unitSection (ProperCone.innerDual G), ∀ d ∈ unitSection (ProperCone.innerDual G),
    c ≤ ⟪b,d⟫
  rmem : r ∈ ConvexCone.hull ℝ G
  tmem : t ∈ ConvexCone.hull ℝ G
  runit : ‖r‖ = 1
  tunit : ‖t‖ = 1
  aunit : ‖axis‖ = 1
  nr : ⟪n,r⟫ = 0
  na : ⟪n,axis⟫ = 0
  ra : ⟪r,axis⟫ = 0
  m_eq : m = c • n + k • r
  t_eq : t = k • n - c • r
  expand : ∀ w : Space, w = ⟪n,w⟫ • n + ⟪r,w⟫ • r + ⟪axis,w⟫ • axis

theorem exists_minimum_link_lune {G : Set Space} (hG : G.Finite)
    (hexp : ∀ w ∈ G, exposedRay G w) (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) : Nonempty (LinkLune G) := by
  obtain ⟨n, hn, m, hm, hlo, hhi, hmin⟩ := exists_minimum_link_supports hG hexp hfull
  let c := ⟪n,m⟫
  let k := Real.sqrt (1-c^2)
  have hpos : 0 < 1-c^2 := by
    dsimp [c]
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + ⟪n,m⟫ by linarith)]
  have hk : 0 < k := Real.sqrt_pos.mpr hpos
  have hk2 : k^2 = 1-c^2 := Real.sq_sqrt hpos.le
  let r := k⁻¹ • (m - c • n)
  let t := k⁻¹ • (n - c • m)
  have hn1 := (mem_unitSection.mp hn).2
  have hm1 := (mem_unitSection.mp hm).2
  have hmn : ⟪m,n⟫ = c := real_inner_comm _ _
  have normContact {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪v,u⟫ = c) :
      ‖k⁻¹ • (v - c • u)‖ = 1 := by
    have hh := norm_sub_sq_real v (c • u)
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs, huv] at hh
    have he : ‖v - c • u‖ = k := by nlinarith [norm_nonneg (v - c • u)]
    simp [norm_smul, he, Real.norm_eq_abs, abs_of_pos hk, hk.ne']
  have hr := normContact hn1 hm1 hmn
  have ht := normContact hm1 hn1 (show ⟪n,m⟫ = c from rfl)
  have hnr : ⟪n,r⟫ = 0 := by
    simp [r, real_inner_smul_right, inner_sub_right, c, hn1]
  obtain ⟨a, ha, hna, hra, he⟩ := complete_orthogonal_pair hn1 hr hnr
  have hne : G.Nonempty := (Set.ncard_pos hG).mp (by have := three_le_ncard_of_full_link hG hfull; omega)
  have hrem := minimum_link_contact_mem hG hpointed hne hn hm hlo hhi (fun b hb ↦ hmin b hb m hm)
  have htem : n - c • m ∈ ConvexCone.hull ℝ G := by
    rw [← hmn]
    apply minimum_link_contact_mem hG hpointed hne hm hn
    · rwa [hmn]
    · rwa [hmn]
    · intro b hb
      simpa only [real_inner_comm m n, real_inner_comm b n] using hmin n hn b hb
  have hme : m = c • n + k • r := by simp [r, smul_smul, hk.ne']
  have hte : t = k • n - c • r := by
    dsimp only [t]
    nth_rw 1 [hme]
    suffices heq : ∀ x y : Space, k⁻¹ • (x - c • (c • x + k • y)) = k • x - c • y by exact heq n r
    intro x y
    match_scalars <;> field_simp [hk.ne']
    nlinarith
  exact ⟨⟨n, m, r, t, a, c, k, hn, hm, rfl, hlo, hhi, hk, hk2, hmin,
    (ConvexCone.hull ℝ G).smul_mem (inv_pos.mpr hk) hrem,
    (ConvexCone.hull ℝ G).smul_mem (inv_pos.mpr hk) htem, hr, ht, ha, hnr, hna, hra,
    hme, hte, he⟩⟩

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

theorem coordinates_eq (w : Space) :
    w = (⟪L.m,w⟫ / L.k) • L.r + (⟪L.n,w⟫ / L.k) • L.t + ⟪L.axis,w⟫ • L.axis := by
  conv_lhs => rw [L.expand w]
  rw [L.m_eq, L.t_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  match_scalars <;> field_simp [L.kpos.ne']
  ring

theorem rt_inner : ⟪L.r,L.t⟫ = -L.c := by
  simp [L.t_eq, inner_sub_right, real_inner_smul_right, inner_eq_zero_symm.mp L.nr, L.runit]

theorem ta : ⟪L.t,L.axis⟫ = 0 := by
  simp [L.t_eq, inner_sub_left, real_inner_smul_left, L.na, L.ra]

theorem ma : ⟪L.m,L.axis⟫ = 0 := by
  simp [L.m_eq, inner_add_left, real_inner_smul_left, L.na, L.ra]

theorem midpoint_tangent : cornerTangent L.r (L.r + L.t) = L.k • L.n := by
  simp only [cornerTangent, inner_add_right, real_inner_self_eq_norm_sq, L.runit, L.rt_inner]
  rw [L.t_eq]
  module

theorem cut_lower {q : Space} (hq : q ∈ ConvexCone.hull ℝ G) (hcut : ⟪L.axis,q⟫ = 0)
    (hu : ‖q‖ = 1) : 1 - L.c ≤ ⟪L.r + L.t,q⟫ := by
  have hn := dual_on_link (mem_unitSection.mp L.hn).1 hq
  have hm := dual_on_link (mem_unitSection.mp L.hm).1 hq
  rw [real_inner_comm] at hn hm
  let x := ⟪L.m,q⟫ / L.k
  let y := ⟪L.n,q⟫ / L.k
  have hx : 0 ≤ x := div_nonneg hm L.kpos.le
  have hy : 0 ≤ y := div_nonneg hn L.kpos.le
  have hq' : q = x • L.r + y • L.t := by simpa [x, y, hcut] using L.coordinates_eq q
  have hh := norm_add_le (x • L.r) (y • L.t)
  rw [← hq', hu, norm_smul, norm_smul, L.runit, L.tunit] at hh
  simp only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy, mul_one] at hh
  rw [hq', inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_left,
    inner_add_left, show ⟪L.t,L.r⟫ = -L.c from (real_inner_comm _ _).trans L.rt_inner, L.rt_inner]
  simp only [real_inner_self_eq_norm_sq, L.runit, L.tunit]
  nlinarith [mul_nonneg (sub_nonneg.mpr L.chi.le) (sub_nonneg.mpr hh)]

theorem positive_half_inner (hc : L.c < 0) {u v : Space}
    (hu : u ∈ ConvexCone.hull ℝ G) (hv : v ∈ ConvexCone.hull ℝ G)
    (hside : 0 < ⟪L.axis,u⟫ * ⟪L.axis,v⟫) : 0 < ⟪u,v⟫ := by
  have h (w : Space) (hw : w ∈ ConvexCone.hull ℝ G) :
      0 ≤ ⟪L.m,w⟫ / L.k ∧ 0 ≤ ⟪L.n,w⟫ / L.k := by
    constructor
    · rw [real_inner_comm]
      exact div_nonneg (dual_on_link (mem_unitSection.mp L.hm).1 hw) L.kpos.le
    · rw [real_inner_comm]
      exact div_nonneg (dual_on_link (mem_unitSection.mp L.hn).1 hw) L.kpos.le
  obtain ⟨hm, hn⟩ := h u hu
  obtain ⟨hm', hn'⟩ := h v hv
  have htr : ⟪L.t,L.r⟫ = -L.c := (real_inner_comm _ _).trans L.rt_inner
  calc
    0 < ⟪L.axis,u⟫ * ⟪L.axis,v⟫ := hside
    _ ≤ ⟪u,v⟫ := by
      conv_rhs => rw [L.coordinates_eq u, L.coordinates_eq v]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, L.runit, L.tunit, L.aunit, L.rt_inner, htr,
        L.ra, inner_eq_zero_symm.mp L.ra, L.ta, inner_eq_zero_symm.mp L.ta,
        one_pow, mul_one, mul_zero, add_zero, zero_add]
      linarith only [mul_nonneg hm (add_nonneg hm' (mul_nonneg hn' (neg_nonneg.mpr hc.le))),
        mul_nonneg hn (add_nonneg (mul_nonneg hm' (neg_nonneg.mpr hc.le)) hn')]

end LinkLune

private theorem isOpen_short_link {G : Set Space} (hG : G.Finite) {u : Space} (hu : u ∈ G) :
    IsOpen {d : Space | shortMaximum G d u} := by
  have he : {d : Space | shortMaximum G d u} = {d : Space | 0 < ⟪d,u⟫} ∩
      ⋂ w ∈ G \ {u}, {d : Space | 0 < ⟪d,cornerTangent u w⟫} := by
    ext d
    simp [shortMaximum, hu]
  rw [he]
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
    ((hG.sdiff (t := {u})).isOpen_biInter fun _ _ ↦
      isOpen_lt continuous_const (continuous_id.inner continuous_const))

theorem skewLink_on_hull {G : Set Space} (hG : G.Finite)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    {d u v w : Space} (hd : d ∈ ConvexCone.hull ℝ G)
    (hu : shortMaximum G d u) (hv : shortMaximum G d v) (hw : shortMaximum G d w) :
    u = v ∨ u = w ∨ v = w := by
  let C := ConvexCone.hull ℝ G
  let U := {x : Space | shortMaximum G x u} ∩ {x : Space | shortMaximum G x v} ∩
    {x : Space | shortMaximum G x w}
  have ho : IsOpen U := ((isOpen_short_link hG hu.1).inter (isOpen_short_link hG hv.1)).inter
    (isOpen_short_link hG hw.1)
  have hc : d ∈ closure (interior (C : Set Space)) := by
    rw [C.convex.closure_interior_eq_closure_of_nonempty_interior hfull]
    exact subset_closure hd
  obtain ⟨x, ⟨⟨hxu, hxv⟩, hxw⟩, hx⟩ := mem_closure_iff.mp hc U ho ⟨⟨hu,hv⟩,hw⟩
  exact hskew _ hx _ _ _ hxu hxv hxw

private theorem eventually_pos_linear_tilt {b s : ℝ} (hb : 0 ≤ b) (hs : b = 0 → 0 < s) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < b + e*s := by
  rcases hb.eq_or_lt with he | hp
  · have hh := hs he.symm
    rw [← he]
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e he'
    simpa using mul_pos he' hh
  · have hf : Continuous (fun e : ℝ ↦ b + e*s) := by fun_prop
    exact (continuousAt_const.eventually_lt hf.continuousAt (by simpa using hp)).filter_mono
      nhdsWithin_le_nhds

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

theorem tilted_contact_short (hG : G.Finite) (hr : L.r ∈ G)
    (hface : ∀ w ∈ G, w ≠ L.r → ⟪L.n,w⟫ = 0 → 0 < ⟪L.axis,w⟫) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (L.r + L.t + e • L.axis) L.r := by
  have hbase : ⟪L.r + L.t,L.r⟫ = 1 - L.c := by
    simp [inner_add_left, L.runit, show ⟪L.t,L.r⟫ = -L.c from (real_inner_comm _ _).trans L.rt_inner,
      sub_eq_add_neg]
  have hid (w : Space) (e : ℝ) :
      ⟪L.r + L.t + e • L.axis,cornerTangent L.r w⟫ = L.k * ⟪L.n,w⟫ + e * ⟪L.axis,w⟫ := by
    have hh := congrArg (fun x : Space ↦ ⟪x,w⟫) L.midpoint_tangent
    simp only [cornerTangent, inner_sub_left, real_inner_smul_left] at hh
    simp only [cornerTangent, inner_add_left, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, inner_eq_zero_symm.mp L.ra, mul_zero]
    rw [inner_add_right] at hh
    rw [inner_add_left] at hh
    rw [show ⟪L.t,L.r⟫ = ⟪L.r,L.t⟫ from real_inner_comm _ _]
    linarith
  have hcond : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ w ∈ G \ {L.r},
      0 < L.k * ⟪L.n,w⟫ + e * ⟪L.axis,w⟫ := by
    rw [(hG.sdiff (t := {L.r})).eventually_all]
    intro w hw
    have hnon := (mem_unitSection.mp L.hn).1 hw.1
    change 0 ≤ ⟪w,L.n⟫ at hnon
    rw [real_inner_comm] at hnon
    apply eventually_pos_linear_tilt (mul_nonneg L.kpos.le hnon)
    exact fun hz ↦ hface w hw.1 hw.2 ((mul_eq_zero.mp hz).resolve_left L.kpos.ne')
  filter_upwards [hcond] with e he
  refine ⟨hr, ?_, fun w hw hne ↦ (hid w e) ▸ he w ⟨hw,hne⟩⟩
  rw [inner_add_left, hbase, real_inner_smul_left, inner_eq_zero_symm.mp L.ra, mul_zero, add_zero]
  exact sub_pos.mpr L.chi

theorem side_witness_below_cut {w : Space} (hw : ‖w‖ = 1) (hne : w ≠ L.r)
    (hcontact : ⟪L.n,w⟫ = 0) : ⟪L.r + L.t,w⟫ < 1 - L.c := by
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hw, L.runit, real_inner_comm] at hh
  rw [inner_add_left, L.t_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hcontact]
  nlinarith [mul_pos (sub_pos.mpr L.chi) (show 0 < 1 - ⟪L.r,w⟫ by linarith)]

def reverseAxis : LinkLune G where
  __ := L
  axis := -L.axis
  aunit := by simp [L.aunit]
  na := by simp [L.na]
  ra := by simp [L.ra]
  expand := fun w ↦ by simpa using L.expand w

noncomputable def swapSupports : LinkLune G where
  n := L.m
  m := L.n
  r := L.t
  t := L.r
  axis := L.axis
  c := L.c
  k := L.k
  hn := L.hm
  hm := L.hn
  c_eq := L.c_eq.trans (real_inner_comm _ _)
  clo := L.clo
  chi := L.chi
  kpos := L.kpos
  ksquared := L.ksquared
  hmin := L.hmin
  rmem := L.tmem
  tmem := L.rmem
  runit := L.tunit
  tunit := L.runit
  aunit := L.aunit
  nr := by
    rw [L.m_eq, L.t_eq]
    simp only [inner_sub_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, (mem_unitSection.mp L.hn).2, L.runit, L.nr,
      inner_eq_zero_symm.mp L.nr]
    ring
  na := L.ma
  ra := L.ta
  m_eq := by
    rw [L.m_eq, L.t_eq]
    match_scalars <;> nlinarith [L.ksquared]
  t_eq := by
    rw [L.m_eq, L.t_eq]
    match_scalars <;> nlinarith [L.ksquared]
  expand := by
    intro w
    conv_lhs => rw [L.expand w]
    rw [L.m_eq, L.t_eq]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    match_scalars
    · linear_combination -⟪L.n,w⟫ * L.ksquared
    · linear_combination -⟪L.r,w⟫ * L.ksquared
    · rfl

theorem side_core_tilt (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hface : ∀ w ∈ G, ⟪L.n,w⟫ = 0 → 0 ≤ ⟪L.axis,w⟫) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ w ∈ G, 0 < ⟪L.r + L.t + e • L.axis,w⟫ := by
  rw [hG.eventually_all]
  intro w hw
  have hn := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull hw)
  have hm := dual_on_link (mem_unitSection.mp L.hm).1 (ConvexCone.subset_hull hw)
  rw [real_inner_comm] at hn hm
  let x := ⟪L.m,w⟫ / L.k
  let y := ⟪L.n,w⟫ / L.k
  have hx : 0 ≤ x := div_nonneg hm L.kpos.le
  have hy : 0 ≤ y := div_nonneg hn L.kpos.le
  have mid : ⟪L.r + L.t,w⟫ = (1-L.c)*(x+y) := by
    conv_lhs => rw [L.coordinates_eq w]
    simp only [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
      L.runit, L.tunit, L.ra, L.ta, L.rt_inner,
      show ⟪L.t,L.r⟫ = -L.c from (real_inner_comm _ _).trans L.rt_inner]
    dsimp [x,y]
    ring
  simp only [inner_add_left, real_inner_smul_left] at mid ⊢
  rw [mid]
  apply eventually_pos_linear_tilt (mul_nonneg (sub_nonneg.mpr L.chi.le) (add_nonneg hx hy))
  intro hz
  have hxy := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr L.chi).ne'
  have hx0 : x = 0 := by linarith
  have hy0 : y = 0 := by linarith
  have hn0 := (div_eq_zero_iff.mp hy0).resolve_right L.kpos.ne'
  refine lt_of_le_of_ne (hface w hw hn0) ?_
  intro haz
  have he := L.coordinates_eq w
  rw [show ⟪L.m,w⟫ / L.k = 0 from hx0, show ⟪L.n,w⟫ / L.k = 0 from hy0, ← haz] at he
  simp only [zero_smul, add_zero] at he
  have hnorm := hunit _ hw
  simp [he] at hnorm

end LinkLune

private theorem strict_on_link {G : Set Space} {p x : Space}
    (hp : ∀ w ∈ G, 0 < ⟪p,w⟫) (hx : x ∈ ConvexCone.hull ℝ G) : 0 < ⟪p,x⟫ := by
  let C : ConvexCone ℝ Space := {
    carrier := {w | 0 < ⟪p,w⟫}
    smul_mem' := fun t ht w hw ↦ by
      change 0 < ⟪p,t • w⟫
      rw [real_inner_smul_right]
      exact mul_pos ht hw
    add_mem' := fun v hv w hw ↦ by
      change 0 < ⟪p,v+w⟫
      rw [inner_add_right]
      exact add_pos hv hw }
  exact ConvexCone.hull_min (C := C) hp hx

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

theorem contact_on_axis_cut {w : Space} (hw : w ∈ G) (hu : ‖w‖ = 1)
    (hn : ⟪L.n,w⟫ = 0) (ha : ⟪L.axis,w⟫ = 0) : w = L.r := by
  have he := L.coordinates_eq w
  simp only [hn, ha, zero_div, zero_smul, add_zero] at he
  have hnon := dual_on_link (mem_unitSection.mp L.hm).1 (ConvexCone.subset_hull hw)
  rw [real_inner_comm] at hnon
  have h := congrArg norm he
  rw [hu, norm_smul, L.runit, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hnon L.kpos.le)] at h
  simpa only [← h, one_smul] using he

theorem one_sided_contact_vertex (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hface : ∀ w ∈ G, ⟪L.n,w⟫ = 0 → 0 ≤ ⟪L.axis,w⟫) :
    L.r ∈ G ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (L.r + L.t + e • L.axis) L.r := by
  have hstrict w (hw : w ∈ G) (hne : w ≠ L.r) (hn : ⟪L.n,w⟫ = 0) : 0 < ⟪L.axis,w⟫ :=
    lt_of_le_of_ne (hface _ hw hn) fun hz ↦ hne (L.contact_on_axis_cut hw (hunit _ hw) hn hz.symm)
  have hr : L.r ∈ G := by
    by_contra hnot
    have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ w ∈ G, 0 < ⟪L.n + e • L.axis,w⟫ := by
      rw [hG.eventually_all]
      intro w hw
      have hn := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull hw)
      rw [real_inner_comm] at hn
      simp only [inner_add_left, real_inner_smul_left]
      exact eventually_pos_linear_tilt hn (hstrict _ hw (fun he ↦ hnot (he ▸ hw)))
    obtain ⟨e, he⟩ := hh.exists
    have hp := strict_on_link he L.rmem
    simp [inner_add_left, real_inner_smul_left, L.nr, inner_eq_zero_symm.mp L.ra] at hp
  exact ⟨hr, L.tilted_contact_short hG hr hstrict⟩

theorem side_tilt_mem {w : Space} (hw : w ∈ G) (hface : ⟪L.n,w⟫ = 0) (ha : 0 < ⟪L.axis,w⟫) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, L.r + L.t + e • L.axis ∈ ConvexCone.hull ℝ G := by
  let x := ⟪L.r,w⟫
  let z := ⟪L.axis,w⟫
  have he : w = x • L.r + z • L.axis := by simpa [x,z,hface] using L.expand w
  have hc : Continuous (fun e : ℝ ↦ 1 - e/z*x) := by fun_prop
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < 1 - e/z*x := (continuousAt_const.eventually_lt hc.continuousAt
    (by simp : (0 : ℝ) < 1 - 0/z*x)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hevent, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e hcoef epos
  let C := ConvexCone.hull ℝ G
  have hsum := C.add_mem (C.add_mem (C.smul_mem hcoef L.rmem) L.tmem)
    (C.smul_mem (div_pos epos ha) (ConvexCone.subset_hull hw))
  have hid : (1 - e/z*x) • L.r + L.t + (e/z) • w = L.r + L.t + e • L.axis := by
    conv_lhs => rw [he]
    match_scalars <;> field_simp [show z ≠ 0 from ha.ne']
    ring
  exact hid ▸ hsum

theorem side_max_under_tilt (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hcore : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ w ∈ G, 0 < ⟪L.r + L.t + e • L.axis,w⟫)
    {g : Space} (hg : g ∈ G) (hgap : ⟪L.r + L.t,g⟫ < 1 - L.c)
    (l : StrongDual ℝ Space) (hgside : 0 < l g) (hzero : ∀ q, l q = 0 → ⟪L.axis,q⟫ = 0) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ u, 0 < l u ∧ shortMaximum G (L.r + L.t + e • L.axis) u := by
  have hc : Continuous (fun e : ℝ ↦ ⟪L.r + L.t + e • L.axis,g⟫) := by fun_prop
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, ⟪L.r + L.t + e • L.axis,g⟫ < 1 - L.c :=
    (hc.continuousAt.eventually_lt continuousAt_const
    (by simpa using hgap)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, hcore] with e hgap' hcore'
  apply side_short_maximum hG hunit l hg hgside hcore'
  intro q hq hz hu
  conv_rhs => rw [inner_add_left, real_inner_smul_left, hzero _ hz, mul_zero, add_zero]
  exact hgap'.trans_le (L.cut_lower hq (hzero _ hz) hu)

private theorem negative_face_contact (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G) :
    ∃ w ∈ G, ⟪L.n,w⟫ = 0 ∧ ⟪L.axis,w⟫ < 0 := by
  by_contra! hface
  obtain ⟨_, hrshort⟩ := L.one_sided_contact_vertex hG hunit hface
  have hex : ∃ w ∈ G, ⟪L.m,w⟫ = 0 ∧ 0 < ⟪L.axis,w⟫ := by
    by_contra! hneg
    apply incompatible_tilts hG L.hn L.hm L.aunit L.na L.ma
      (L.c_eq ▸ L.clo) (L.c_eq ▸ L.hmin)
    · intro u hu hn
      rw [real_inner_comm] at hn ⊢
      exact hface _ hu hn
    · intro u hu hm
      rw [real_inner_comm] at hm ⊢
      exact hneg _ hu hm
  obtain ⟨g, hg, hmg, hag⟩ := hex
  have hmem : ∀ᶠ e : ℝ in 𝓝[>] 0, L.r + L.t + e • L.axis ∈ ConvexCone.hull ℝ G := by
    simpa only [swapSupports, add_comm L.r L.t] using L.swapSupports.side_tilt_mem hg hmg hag
  have gap {w : Space} (hw : w ∈ G) (hmw : ⟪L.m,w⟫ = 0) (ha : ⟪L.axis,w⟫ ≠ 0) :
      ⟪L.r + L.t,w⟫ < 1 - L.c := by
    have hn : w ≠ L.t := fun he ↦ ha (he ▸ inner_eq_zero_symm.mp L.ta)
    simpa only [swapSupports, add_comm L.r L.t] using
      L.swapSupports.side_witness_below_cut (hunit _ hw) hn hmw
  have hcore := L.side_core_tilt hG hunit hface
  have hplus := L.side_max_under_tilt hG hunit hcore hg (gap hg hmg hag.ne')
    (innerSL ℝ L.axis) hag (fun _ hz ↦ hz)
  have har := inner_eq_zero_symm.mp L.ra
  have hat := inner_eq_zero_symm.mp L.ta
  by_cases hmface : ∀ w ∈ G, ⟪L.m,w⟫ = 0 → 0 ≤ ⟪L.axis,w⟫
  · have hs : ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (L.r + L.t + e • L.axis) L.t := by
      simpa only [swapSupports, add_comm L.r L.t] using
        (L.swapSupports.one_sided_contact_vertex hG hunit hmface).2
    obtain ⟨e, he, hr, ht, p, hp, hps⟩ := (hmem.and (hrshort.and (hs.and hplus))).exists
    change 0 < ⟪L.axis,p⟫ at hp
    rcases skewLink_on_hull hG hfull hskew he hr ht hps with h | h | h
    · have hh := L.rt_inner
      rw [← h, real_inner_self_eq_norm_sq, L.runit] at hh
      linarith [L.clo]
    · exact hp.ne' (h ▸ har)
    · exact hp.ne' (h ▸ hat)
  · push Not at hmface
    obtain ⟨g', hg', hmg', hag'⟩ := hmface
    have hminus := L.side_max_under_tilt hG hunit hcore hg' (gap hg' hmg' hag'.ne)
      (-(innerSL ℝ L.axis)) (by simpa using hag') (fun q hz ↦ by simpa using hz)
    obtain ⟨e, he, hr, ⟨p,hp,hps⟩, q,hq,hqs⟩ := (hmem.and (hrshort.and (hplus.and hminus))).exists
    change 0 < ⟪L.axis,p⟫ at hp
    change 0 < -⟪L.axis,q⟫ at hq
    rcases skewLink_on_hull hG hfull hskew he hr hps hqs with h | h | h
    · exact hp.ne' (h ▸ har)
    · exact (neg_pos.mp hq).ne (h ▸ har)
    · rw [h] at hp
      linarith

/-- Each support face has generators on both sides of the plane of the two normals. -/
theorem two_sided_contacts (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G) :
    ∀ n ∈ ({L.n,L.m} : Set Space),
      (∃ w ∈ G, ⟪n,w⟫ = 0 ∧ 0 < ⟪L.axis,w⟫) ∧
      (∃ w ∈ G, ⟪n,w⟫ = 0 ∧ ⟪L.axis,w⟫ < 0) := by
  have h (K : LinkLune G) :
      (∃ w ∈ G, ⟪K.n,w⟫ = 0 ∧ 0 < ⟪K.axis,w⟫) ∧
      (∃ w ∈ G, ⟪K.n,w⟫ = 0 ∧ ⟪K.axis,w⟫ < 0) := by
    refine ⟨?_, K.negative_face_contact hG hunit hfull hskew⟩
    simpa only [reverseAxis, inner_neg_left, neg_lt_zero] using
      K.reverseAxis.negative_face_contact hG hunit hfull hskew
  intro n hn
  rcases hn with rfl | hn
  · exact h L
  · obtain rfl : n = L.m := hn
    exact h L.swapSupports

end LinkLune

private def closedShort (G : Set Space) (d u : Space) : Prop :=
  u ∈ G ∧ 0 ≤ ⟪d,u⟫ ∧ ∀ w ∈ G, w ≠ u → 0 < ⟪d,cornerTangent u w⟫

private theorem skew_three_closed {G : Set Space} (hG : G.Finite)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    {d u v w : Space} (hd : d ∈ ConvexCone.hull ℝ G)
    (hu : closedShort G d u) (hv : closedShort G d v) (hw : closedShort G d w) :
    u = v ∨ u = w ∨ v = w := by
  obtain ⟨p,hp,hcore⟩ := exists_interior_core hG ⟨u,hu.1⟩ hpointed hfull
  have hs x (hx : closedShort G d x) :
      ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (d + e • p) x := by
    have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ b ∈ G \ {x}, 0 < ⟪d + e • p,cornerTangent x b⟫ := by
      rw [(hG.sdiff (t := {x})).eventually_all]
      intro b hb
      simp only [inner_add_left, real_inner_smul_left]
      have h := hx.2.2 _ hb.1 hb.2
      exact eventually_pos_linear_tilt h.le (fun e ↦ False.elim (h.ne' e))
    filter_upwards [hh, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e hh' he
    refine ⟨hx.1, ?_, fun _ hb hb' ↦ hh' _ ⟨hb,hb'⟩⟩
    rw [inner_add_left, real_inner_smul_left]
    exact add_pos_of_nonneg_of_pos hx.2.1 (mul_pos he (hcore _ hx.1))
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hu',hv',hw'⟩ := (he.and ((hs u hu).and ((hs v hv).and (hs w hw)))).exists
  exact skewLink_on_hull hG hfull hskew ((ConvexCone.hull ℝ G).add_mem hd
    ((ConvexCone.hull ℝ G).smul_mem he (interior_subset hp))) hu' hv' hw'

private theorem closedShort_of_side_min {G : Set Space} (hunit : ∀ w ∈ G, ‖w‖ = 1)
    {d u p : Space} (hp : ∀ w ∈ G, 0 < ⟪p,w⟫) (l : StrongDual ℝ Space)
    (hu : u ∈ G) (hlu : 0 < l u) (hdu : 0 ≤ ⟪d,u⟫)
    (hmin : ∀ w ∈ G, 0 < l w → ⟪d,u⟫ ≤ ⟪d,w⟫)
    (hzero : ⟪d,u⟫ = 0 → ∀ w ∈ G, w ≠ u → 0 < ⟪d,w⟫)
    (hcut : ∀ q ∈ ConvexCone.hull ℝ G, l q = 0 → ‖q‖ = 1 → ⟪d,u⟫ < ⟪d,q⟫) :
    closedShort G d u := by
  refine ⟨hu, hdu, fun w hw hne ↦ ?_⟩
  rw [cornerTangent, inner_sub_right, real_inner_smul_right]
  rcases hdu.eq_or_lt with hz | hpos
  · simpa [← hz] using hzero hz.symm w hw hne
  have huu := hunit u hu
  have hlt : ⟪u,w⟫ * ⟪d,u⟫ < ⟪d,u⟫ := by
    have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, hunit _ hw, huu, real_inner_comm] at hh
    simpa using mul_lt_mul_of_pos_right (show ⟪u,w⟫ < 1 by linarith) hpos
  rcases lt_trichotomy 0 (l w) with h | h | h
  · linarith [hmin w hw h]
  · linarith [hcut w (ConvexCone.subset_hull hw) h.symm (hunit _ hw)]
  let b := l u
  let c := -(l w)
  let v := c • u + b • w
  have hc : 0 < c := neg_pos.mpr h
  have hb : 0 < b := hlu
  have hv : v ∈ ConvexCone.hull ℝ G := (ConvexCone.hull ℝ G).add_mem
    ((ConvexCone.hull ℝ G).smul_mem hc (ConvexCone.subset_hull hu))
    ((ConvexCone.hull ℝ G).smul_mem hb (ConvexCone.subset_hull hw))
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr fun hz ↦ by
    have hh := strict_on_link hp hv
    simp [hz] at hh
  have hlv : l v = 0 := by simp [v, c, b, map_add, map_smul]; ring
  have hh := hcut (‖v‖⁻¹ • v) ((ConvexCone.hull ℝ G).smul_mem (inv_pos.mpr hn) hv)
    (by simp [hlv]) (by simp [norm_smul, hn.ne'])
  rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hn] at hh
  have hvu := real_inner_le_norm u v
  rw [huu, one_mul] at hvu
  have hstrict := (mul_le_mul_of_nonneg_left hvu hpos.le).trans_lt hh
  simp only [v, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, huu,
    one_pow, mul_one] at hstrict
  by_contra! hbad
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hbad]

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

def halfVertices := {w ∈ G | 0 < ⟪L.axis,w⟫}

private theorem horizontal_coords {d : Space} (hd : ⟪d,L.axis⟫ = 0) {w : Space}
    (hw : w ∈ ConvexCone.hull ℝ G) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      w = x • L.r + y • L.t + ⟪L.axis,w⟫ • L.axis ∧ ⟪d,w⟫ = x * ⟪d,L.r⟫ + y * ⟪d,L.t⟫ := by
  have hn := dual_on_link (mem_unitSection.mp L.hn).1 hw
  have hm := dual_on_link (mem_unitSection.mp L.hm).1 hw
  rw [real_inner_comm] at hn hm
  refine ⟨_, _, div_nonneg hm L.kpos.le, div_nonneg hn L.kpos.le, L.coordinates_eq _, ?_⟩
  conv_lhs => rw [L.coordinates_eq w]
  simp [inner_add_right, real_inner_smul_right, hd]

private theorem horizontal_min_closed {d u p : Space} (hp : ∀ w ∈ G, 0 < ⟪p,w⟫)
    (hunit : ∀ w ∈ G, ‖w‖ = 1) (hd : ⟪d,L.axis⟫ = 0)
    (hdr : 0 < ⟪d,L.r⟫) (hdt : 0 < ⟪d,L.t⟫)
    (hs : ∀ n ∈ ({L.n,L.m} : Set Space), ∃ g ∈ L.halfVertices, ⟪n,g⟫ = 0)
    (hu : u ∈ L.halfVertices) (hmin : ∀ w ∈ L.halfVertices, ⟪d,u⟫ ≤ ⟪d,w⟫) :
    closedShort G d u := by
  have bounds {w : Space} (hw : w ∈ G) :
      0 ≤ ⟪d,w⟫ ∧ (⟪d,w⟫ = 0 → w = ⟪L.axis,w⟫ • L.axis) := by
    obtain ⟨x,y,hx,hy,he,hi⟩ := L.horizontal_coords hd (ConvexCone.subset_hull hw)
    refine ⟨hi ▸ add_nonneg (mul_nonneg hx hdr.le) (mul_nonneg hy hdt.le), ?_⟩
    intro hz
    have hh := (add_eq_zero_iff_of_nonneg (mul_nonneg hx hdr.le) (mul_nonneg hy hdt.le)).mp
      (hi ▸ hz)
    simpa [(mul_eq_zero.mp hh.1).resolve_right hdr.ne',
      (mul_eq_zero.mp hh.2).resolve_right hdt.ne'] using he
  apply closedShort_of_side_min hunit hp (innerSL ℝ L.axis) hu.1 hu.2 (bounds hu.1).1
    (fun w hw ha ↦ hmin w ⟨hw,ha⟩)
  · intro hz w hw hne
    refine lt_of_le_of_ne (bounds hw).1 ?_
    intro hzero
    have unitPole {v : Space} (hv : v ∈ G) (hz : ⟪d,v⟫ = 0) : v = L.axis ∨ v = -L.axis := by
      have he := (bounds hv).2 hz
      have hi := congrArg norm he
      rw [hunit _ hv, norm_smul, L.aunit, mul_one, Real.norm_eq_abs] at hi
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi.symm with h | h
      · exact Or.inl (by simpa [h] using he)
      · exact Or.inr (by simpa [h] using he)
    rcases unitPole hu.1 hz with h | h <;> rcases unitPole hw hzero.symm with h' | h'
    · exact hne (h'.trans h.symm)
    · have h₁ := hp _ hu.1
      have h₂ := hp _ hw
      rw [h] at h₁
      rw [h',inner_neg_right] at h₂
      linarith
    · have h₁ := hp _ hu.1
      have h₂ := hp _ hw
      rw [h,inner_neg_right] at h₁
      rw [h'] at h₂
      linarith
    · exact hne (h'.trans h.symm)
  · intro q hq hz hqu
    have endpoint (K : LinkLune G) (hk : ⟪d,K.axis⟫ = 0) (hkr : 0 < ⟪d,K.r⟫)
        (hg : ∃ g ∈ L.halfVertices, ⟪K.n,g⟫ = 0) (ha : K.axis = L.axis) :
        ⟪d,u⟫ < ⟪d,K.r⟫ := by
      obtain ⟨g,hg,hng⟩ := hg
      have hne : g ≠ K.r := by
        intro he
        have hpos := hg.2
        change 0 < ⟪L.axis,g⟫ at hpos
        rw [he, ← ha, inner_eq_zero_symm.mp K.ra] at hpos
        exact hpos.false
      have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      rw [norm_sub_sq_real, hunit _ hg.1, K.runit, real_inner_comm] at hh
      have he := congrArg (fun w : Space ↦ ⟪d,w⟫) (K.expand g)
      simp only [inner_add_right, real_inner_smul_right, hng, zero_mul, zero_add, hk, mul_zero,
        add_zero] at he
      have hlt : ⟪K.r,g⟫ < 1 := by linarith
      exact (hmin _ hg).trans_lt (by rw [he]; simpa using mul_lt_mul_of_pos_right hlt hkr)
    have hr := endpoint L hd hdr (hs _ (by simp)) rfl
    have ht := endpoint L.swapSupports hd hdt (hs L.m (by simp)) rfl
    change ⟪d,u⟫ < ⟪d,L.t⟫ at ht
    obtain ⟨x,y,hx,hy,he,hi⟩ := L.horizontal_coords hd hq
    change ⟪L.axis,q⟫ = 0 at hz
    simp only [hz, zero_smul, add_zero] at he
    have hxy := norm_add_le (x • L.r) (y • L.t)
    rw [← he,hqu,norm_smul,norm_smul,L.runit,L.tunit] at hxy
    simp only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy, mul_one] at hxy
    let b := min ⟪d,L.r⟫ ⟪d,L.t⟫
    have hb : 0 ≤ b := le_min hdr.le hdt.le
    have h1 := mul_nonneg hx (sub_nonneg.mpr (min_le_left ⟪d,L.r⟫ ⟪d,L.t⟫))
    have h2 := mul_nonneg hy (sub_nonneg.mpr (min_le_right ⟪d,L.r⟫ ⟪d,L.t⟫))
    have h3 := mul_nonneg hb (sub_nonneg.mpr hxy)
    rw [hi]
    exact (lt_min hr ht).trans_le (by dsimp [b] at h3; linarith)

theorem unique_horizontal_min {d : Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hmem : d ∈ ConvexCone.hull ℝ G) (hd : ⟪d,L.axis⟫ = 0)
    (hdr : 0 < ⟪d,L.r⟫) (hdt : 0 < ⟪d,L.t⟫) :
    ∃ u ∈ L.halfVertices, ∀ w ∈ L.halfVertices, w ≠ u → ⟪d,u⟫ < ⟪d,w⟫ := by
  have hs (K : LinkLune G) (hk : ⟪d,K.axis⟫ = 0) (hr : 0 < ⟪d,K.r⟫) (ht : 0 < ⟪d,K.t⟫) :
      ∃ u ∈ K.halfVertices, (∀ w ∈ K.halfVertices, ⟪d,u⟫ ≤ ⟪d,w⟫) ∧
        ∀ v ∈ K.halfVertices, (∀ w ∈ K.halfVertices, ⟪d,v⟫ ≤ ⟪d,w⟫) → closedShort G d v := by
    have hfaces (n : Space) (hn : n ∈ ({K.n,K.m} : Set Space)) :
        ∃ g ∈ K.halfVertices, ⟪n,g⟫ = 0 := by
      obtain ⟨g,hg,hgn,ha⟩ := (K.two_sided_contacts hG hunit hfull hskew n hn).1
      exact ⟨g,⟨hg,ha⟩,hgn⟩
    obtain ⟨g,hg,_⟩ := hfaces K.n (by simp)
    obtain ⟨u,hu,hmin⟩ := Set.exists_min_image K.halfVertices (fun w : Space ↦ ⟪d,w⟫)
      (hG.subset fun _ hw ↦ hw.1) ⟨g,hg⟩
    obtain ⟨p,_,hp⟩ := exists_interior_core hG ⟨g,hg.1⟩ hpointed hfull
    exact ⟨u,hu,hmin,fun _ hv hvmin ↦ K.horizontal_min_closed hp hunit hk hr ht hfaces hv hvmin⟩
  obtain ⟨u,hu,hmin,hclosed⟩ := hs L hd hdr hdt
  obtain ⟨v,hv,hmin',hclosed'⟩ := hs L.reverseAxis (by simpa [reverseAxis] using hd) hdr hdt
  have hvneg : ⟪L.axis,v⟫ < 0 := by simpa [halfVertices, reverseAxis] using hv.2
  refine ⟨u,hu,fun w hw hne ↦ lt_of_le_of_ne (hmin _ hw) ?_⟩
  intro heq
  have hb := skew_three_closed hG hpointed hfull hskew hmem (hclosed _ hu hmin)
    (hclosed _ hw (fun z hz ↦ heq ▸ hmin z hz)) (hclosed' _ hv hmin')
  have hp := hu.2
  have hp' := hw.2
  change 0 < ⟪L.axis,u⟫ at hp
  change 0 < ⟪L.axis,w⟫ at hp'
  rcases hb with hh | hh | hh
  · exact hne hh.symm
  · exact hvneg.not_gt (hh ▸ hp)
  · exact hvneg.not_gt (hh ▸ hp')

end LinkLune

private theorem fixed_min_on_segment {S : Set Space} (hs : S.Finite) {a b : Space}
    (hunique : ∀ d ∈ openSegment ℝ a b, ∃ u ∈ S, ∀ w ∈ S, w ≠ u → ⟪d,u⟫ < ⟪d,w⟫) :
    ∃ u ∈ S, ∀ d ∈ segment ℝ a b, ∀ w ∈ S, ⟪d,u⟫ ≤ ⟪d,w⟫ := by
  let I := openSegment ℝ a b
  let x := midpoint ℝ a b
  have hx : x ∈ I := midpoint_mem_openSegment a b
  obtain ⟨u,hu,hx'⟩ := hunique _ hx
  let U := ⋂ w ∈ S \ {u}, {d : Space | ⟪d,u⟫ < ⟪d,w⟫}
  have ho : IsOpen U := (hs.sdiff (t := {u})).isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hweak {d : Space} (hd : d ∈ closure U) (w : Space) (hw : w ∈ S) : ⟪d,u⟫ ≤ ⟪d,w⟫ := by
    by_cases he : w = u
    · simp [he]
    · have hcl : IsClosed {v : Space | ⟪v,u⟫ ≤ ⟪v,w⟫} :=
        isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      apply closure_minimal (s := U) _ hcl hd
      intro v hv
      change ⟪v,u⟫ ≤ ⟪v,w⟫
      have hh : ⟪v,u⟫ < ⟪v,w⟫ := (mem_iInter₂.mp hv) w ⟨hw,he⟩
      exact hh.le
  have hI : I ⊆ U := by
    apply (convex_openSegment (𝕜 := ℝ) a b).isPreconnected.subset_of_closure_inter_subset ho
      ⟨x,hx,mem_iInter₂.mpr (fun w hw ↦ hx' w hw.1 hw.2)⟩
    rintro d ⟨hd,hdi⟩
    obtain ⟨z,hz,hbest⟩ := hunique _ hdi
    have hz' : z = u := by
      by_contra hn
      exact (hbest u hu (Ne.symm hn)).not_ge (hweak hd z hz)
    subst z
    exact mem_iInter₂.mpr (fun w hw ↦ hbest w hw.1 hw.2)
  exact ⟨u,hu,fun _ hd ↦ hweak (closure_mono hI (segment_subset_closure_openSegment hd))⟩

private theorem cone_add_nonnegative_smul {C : ConvexCone ℝ Space} {u v : Space} {s : ℝ}
    (hu : u ∈ C) (hv : v ∈ C) (hs : 0 ≤ s) : u + s • v ∈ C := by
  rcases hs.eq_or_lt with he | hp
  · simpa [← he] using hu
  · exact C.add_mem hu (C.smul_mem hp hv)

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

theorem n_t_inner : ⟪L.n,L.t⟫ = L.k := by
  simp [L.t_eq, inner_sub_right, real_inner_smul_right, L.nr, (mem_unitSection.mp L.hn).2]

theorem m_r_inner : ⟪L.m,L.r⟫ = L.k := by
  simp [L.m_eq, inner_add_left, real_inner_smul_left, L.nr, L.runit]

/-- If the support normals have nonnegative dot product, their open segment stays in the primal
cone. Its unique minimizer on this half is constant. At each end its dot product vanishes, so
it lies on both supports and must be the pole. Reversing the axis would give the opposite pole. -/
private theorem pole_mem_of_nonnegative {L : LinkLune G} (hc : 0 ≤ L.c)
    (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1) (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G) :
    L.axis ∈ G := by
  have normal_mem (K : LinkLune G) (hc' : 0 ≤ K.c) : K.n ∈ ConvexCone.hull ℝ G := by
    have hh := cone_add_nonnegative_smul K.tmem K.rmem hc'
    rw [K.t_eq, sub_add_cancel] at hh
    simpa [smul_smul, K.kpos.ne'] using (ConvexCone.hull ℝ G).smul_mem (inv_pos.mpr K.kpos) hh
  have hm := normal_mem L.swapSupports hc
  change L.m ∈ ConvexCone.hull ℝ G at hm
  obtain ⟨u,hu,hmin⟩ := fixed_min_on_segment (S := L.halfVertices)
    (hs := hG.subset fun _ hw ↦ hw.1) (a := L.n) (b := L.m) (by
      rintro d hd
      apply L.unique_horizontal_min hG hunit hpointed hfull hskew
        ((ConvexCone.hull ℝ G).convex.segment_subset (normal_mem L hc) hm (openSegment_subset_segment _ _ _ hd))
      all_goals obtain ⟨s,t,hs,ht,_,rfl⟩ := hd
      · simp [inner_add_left, real_inner_smul_left, L.na, L.ma]
      · simp [inner_add_left, real_inner_smul_left, L.nr, L.m_r_inner, mul_pos ht L.kpos]
      · have hmt := L.swapSupports.nr
        change ⟪L.m,L.t⟫ = 0 at hmt
        simp [inner_add_left, real_inner_smul_left, L.n_t_inner, hmt, mul_pos hs L.kpos])
  have hz (v : Space) (hv : v ∈ ({L.n,L.m} : Set Space)) (hd : v ∈ segment ℝ L.n L.m)
      (hd' : v ∈ unitSection (ProperCone.innerDual G)) : ⟪v,u⟫ = 0 := by
    obtain ⟨w,hw,hvw,hwa⟩ := (L.two_sided_contacts hG hunit hfull hskew v hv).1
    have h := hmin v hd w ⟨hw,hwa⟩
    rw [hvw] at h
    exact le_antisymm h (by rw [real_inner_comm]; exact (mem_unitSection.mp hd').1 hu.1)
  have he := L.coordinates_eq u
  rw [hz _ (by simp) (left_mem_segment ..) L.hn, hz _ (by simp) (right_mem_segment ..) L.hm] at he
  simp only [zero_div, zero_smul, zero_add] at he
  have hnorm := congrArg norm he
  rw [hunit _ hu.1, norm_smul, L.aunit, mul_one, Real.norm_eq_abs, abs_of_pos hu.2] at hnorm
  have heq : u = L.axis := by simpa [← hnorm] using he
  exact heq ▸ hu.1

theorem acute {L : LinkLune G} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G) : L.c < 0 := by
  by_contra! hc
  have hp := pole_mem_of_nonnegative (L := L) hc hG hunit hpointed hfull hskew
  have hm := pole_mem_of_nonnegative (L := L.reverseAxis) hc hG hunit hpointed hfull hskew
  change -L.axis ∈ G at hm
  have he := (convex_convexHull ℝ G).midpoint_mem (subset_convexHull ℝ G hp) (subset_convexHull ℝ G hm)
  exact hpointed (by simpa [midpoint_eq_smul_add] using he)

end LinkLune

private theorem functional_on_link {G : Set Space} {l : StrongDual ℝ Space}
    (h : ∀ w ∈ G, 0 ≤ l w) {q : Space} (hq : q ∈ ConvexCone.hull ℝ G) : 0 ≤ l q := by
  let p := (InnerProductSpace.toDual ℝ Space).symm l
  have he (v : Space) : ⟪v,p⟫ = l v := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  rw [← he]
  exact dual_on_link (by intro w hw; change 0 ≤ ⟪w,p⟫; rw [he]; exact h _ hw) hq

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

/-- A functional exposing a single generator is positive at each two-sided anchor. -/
private theorem exposing_positive_at_anchor (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    {u : Space} {l : StrongDual ℝ Space} (hu : l u = 0)
    (hl : ∀ w ∈ G, w ≠ u → 0 < l w) : 0 < l L.r := by
  have hnn w (hw : w ∈ G) : 0 ≤ l w := by
    by_cases h : w = u
    · simp [h, hu]
    · exact (hl _ hw h).le
  refine lt_of_le_of_ne (functional_on_link hnn L.rmem) ?_
  intro hzero
  obtain ⟨⟨v,hv,hnv,hav⟩,⟨w,hw,hnw,haw⟩⟩ := L.two_sided_contacts hG hunit hfull hskew L.n (by simp)
  have he {b : Space} (hb : ⟪L.n,b⟫ = 0) : l b = ⟪L.axis,b⟫ * l L.axis := by
    conv_lhs => rw [L.expand b]
    simp [map_add, map_smul, hb, ← hzero]
  have h1 := hnn _ hv
  have h2 := hnn _ hw
  rw [he hnv] at h1
  rw [he hnw] at h2
  have ha := le_antisymm (nonpos_of_mul_nonneg_right h2 haw) (nonneg_of_mul_nonneg_right h1 hav)
  have hve : v = u := by by_contra hn; have hh := hl _ hv hn; simp [he hnv, ha] at hh
  have hwe : w = u := by by_contra hn; have hh := hl _ hw hn; simp [he hnw, ha] at hh
  have heq : v = w := hve.trans hwe.symm
  exact haw.not_gt (heq ▸ hav)

theorem exposed_off_cut (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    {u : Space} (hu : u ∈ G) (hexp : exposedRay G u) : ⟪L.axis,u⟫ ≠ 0 := by
  intro hz
  obtain ⟨l,hlu,hl⟩ := hexp
  have hr := L.exposing_positive_at_anchor hG hunit hfull hskew hlu hl
  have ht := L.swapSupports.exposing_positive_at_anchor hG hunit hfull hskew hlu hl
  change 0 < l L.t at ht
  obtain ⟨x,y,hx,hy,he,_⟩ := L.horizontal_coords L.ra (ConvexCone.subset_hull hu)
  simp only [hz, zero_smul, add_zero] at he
  have hh := congrArg l he
  simp only [map_add, map_smul, smul_eq_mul, hlu] at hh
  obtain ⟨hx',hy'⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hx hr.le) (mul_nonneg hy ht.le)).mp hh.symm
  rw [(mul_eq_zero.mp hx').resolve_right hr.ne', (mul_eq_zero.mp hy').resolve_right ht.ne'] at he
  have hn := hunit _ hu
  simp [he] at hn

theorem fixed_half_selector (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G) :
    ∃ u ∈ L.halfVertices, ∀ d ∈ segment ℝ L.r L.t, ∀ w ∈ L.halfVertices, ⟪d,u⟫ ≤ ⟪d,w⟫ := by
  have hc := acute (L := L) hG hunit hpointed hfull hskew
  apply fixed_min_on_segment (hG.subset fun _ hw ↦ hw.1)
  intro d hd
  apply L.unique_horizontal_min hG hunit hpointed hfull hskew
    ((ConvexCone.hull ℝ G).convex.segment_subset L.rmem L.tmem (openSegment_subset_segment _ _ _ hd))
  all_goals obtain ⟨s,t,hs,ht,_,rfl⟩ := hd
  · simp [inner_add_left, real_inner_smul_left, L.ra, L.ta]
  · have htr : ⟪L.t,L.r⟫ = -L.c := (real_inner_comm _ _).trans L.rt_inner
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, L.runit,
      one_pow, mul_one, htr] using add_pos hs (mul_pos ht (neg_pos.mpr hc))
  · simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, L.tunit,
      one_pow, mul_one, L.rt_inner] using add_pos (mul_pos hs (neg_pos.mpr hc)) ht

theorem half_selector_cover (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hexp : ∀ w ∈ G, exposedRay G w) (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    {u v : Space} (hu : u ∈ L.halfVertices) (hv : v ∈ L.reverseAxis.halfVertices) :
    ∀ w ∈ G, 0 < ⟪w,u⟫ ∨ 0 < ⟪w,v⟫ := by
  have hc := acute (L := L) hG hunit hpointed hfull hskew
  have hvneg : ⟪L.axis,v⟫ < 0 := by simpa [halfVertices, reverseAxis] using hv.2
  intro w hw
  rcases lt_or_gt_of_ne (L.exposed_off_cut hG hunit hfull hskew hw (hexp _ hw)) with h | h
  · exact Or.inr (L.positive_half_inner hc (ConvexCone.subset_hull hw) (ConvexCone.subset_hull hv.1)
      (mul_pos_of_neg_of_neg h hvneg))
  · exact Or.inl (L.positive_half_inner hc (ConvexCone.subset_hull hw) (ConvexCone.subset_hull hu.1)
      (mul_pos h hu.2))

private theorem half_min_at_anchor {u : Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hu : u ∈ L.halfVertices)
    (hmin : ∀ w ∈ L.halfVertices, ⟪L.r,u⟫ ≤ ⟪L.r,w⟫) : closedShort G L.r u := by
  obtain ⟨p,_,hp⟩ := exists_interior_core hG ⟨u,hu.1⟩ hpointed hfull
  apply L.horizontal_min_closed hp hunit L.ra (by simp [L.runit])
    (L.rt_inner ▸ neg_pos.mpr (acute (L := L) hG hunit hpointed hfull hskew)) _ hu hmin
  intro n hn
  obtain ⟨g,hg,hgn,ha⟩ := (L.two_sided_contacts hG hunit hfull hskew n hn).1
  exact ⟨g,⟨hg,ha⟩,hgn⟩

theorem anchor_face_selector_nonobtuse {u : Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hu : u ∈ L.halfVertices) (hface : ⟪L.n,u⟫ = 0)
    (hmin : ∀ w ∈ L.halfVertices, ⟪L.r,u⟫ ≤ ⟪L.r,w⟫) : nonobtuse G u := by
  obtain ⟨b,hb,hub,hnb,hrep⟩ := complete_orthogonal_pair (hunit _ hu.1)
    (mem_unitSection.mp L.hn).2 (inner_eq_zero_symm.mp hface)
  have he (w : Space) : cornerTangent u w = ⟪L.n,w⟫ • L.n + ⟪b,w⟫ • b := by
    unfold cornerTangent
    nth_rw 1 [hrep w]
    abel
  have hh := L.half_min_at_anchor hG hunit hpointed hfull hskew hu hmin
  have hpos (w : Space) (hw : w ∈ G) (hne : w ≠ u) : 0 < ⟪b,w⟫ * ⟪L.r,b⟫ := by
    have h := hh.2.2 _ hw hne
    simpa [he, inner_add_right, real_inner_smul_right, inner_eq_zero_symm.mp L.nr] using h
  have hn (w : Space) (hw : w ∈ G) : 0 ≤ ⟪L.n,w⟫ := by
    rw [real_inner_comm]
    exact (mem_unitSection.mp L.hn).1 hw
  intro w hw v hv
  rw [he, he]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hnb, inner_eq_zero_symm.mp hnb, mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq,
    (mem_unitSection.mp L.hn).2, hb, one_pow, mul_one]
  refine add_nonneg (mul_nonneg (hn v hv) (hn w hw)) ?_
  by_cases hw' : w = u
  · simp [hw', inner_eq_zero_symm.mp hub]
  by_cases hv' : v = u
  · simp [hv', inner_eq_zero_symm.mp hub]
  rcases (mul_pos_iff.mp (hpos _ hw hw')) with h | h <;>
    rcases (mul_pos_iff.mp (hpos _ hv hv')) with h' | h'
  · exact mul_nonneg h'.1.le h.1.le
  · linarith [h.2,h'.2]
  · linarith [h.2,h'.2]
  · exact mul_nonneg_of_nonpos_of_nonpos h'.1.le h.1.le

end LinkLune

/-- One edge out of a corner, with its supporting functional. -/
structure LinkEdge (G : Set Space) (u : Space) where
  v : Space
  mem : v ∈ G
  ne : v ≠ u
  l : StrongDual ℝ Space
  base : l u = 0
  tip : l v = 0
  strict : ∀ w ∈ G, w ≠ u → w ≠ v → 0 < l w

private theorem LinkEdge.nonneg {G : Set Space} {u : Space} (E : LinkEdge G u)
    {w : Space} (hw : w ∈ G) : 0 ≤ E.l w := by
  by_cases h : w = u
  · simp [h,E.base]
  by_cases h' : w = E.v
  · simp [h',E.tip]
  exact (E.strict _ hw h h').le

private theorem edge_positive_anchor {G : Set Space} (L : LinkLune G) {u : Space}
    (E : LinkEdge G u) (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hnu : 0 < ⟪L.n,u⟫) : 0 < E.l L.r := by
  refine lt_of_le_of_ne (functional_on_link (fun _ hw ↦ E.nonneg hw) L.rmem) ?_
  intro hz
  obtain ⟨⟨g,hg,hng,hag⟩,⟨b,hb,hnb,hab⟩⟩ := L.two_sided_contacts hG hunit hfull hskew L.n (by simp)
  have he {w : Space} (hn : ⟪L.n,w⟫ = 0) : E.l w = ⟪L.axis,w⟫ * E.l L.axis := by
    conv_lhs => rw [L.expand w]
    simp [map_add, map_smul, hn, ← hz]
  have h1 := E.nonneg hg
  have h2 := E.nonneg hb
  rw [he hng] at h1
  rw [he hnb] at h2
  have ha := le_antisymm (nonpos_of_mul_nonneg_right h2 hab) (nonneg_of_mul_nonneg_right h1 hag)
  have ht {w : Space} (hw : w ∈ G) (hn : ⟪L.n,w⟫ = 0) : w = E.v := by
    by_contra hn'
    have hwu : w ≠ u := fun h ↦ hnu.ne' (h ▸ hn)
    have hh := E.strict w hw hwu hn'
    simp [he hn, ha] at hh
  exact hab.not_gt ((show g = b from (ht hg hng).trans (ht hb hnb).symm) ▸ hag)

private theorem tangent_slope_extrema {G : Set Space} (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1) (hexp : ∀ w ∈ G, exposedRay G w)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) {u : Space} (hu : u ∈ G) :
    ∃ B C : LinkEdge G u, B.v ≠ C.v ∧ ∀ w ∈ G, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      cornerTangent u w = s • cornerTangent u B.v + t • cornerTangent u C.v := by
  classical
  have hn := three_le_ncard_of_full_link hG hfull
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard hG).mp (by omega)
  have hne : (G \ {u}).Nonempty := by
    by_cases h : i = u
    · exact ⟨j,hj,h ▸ hij.symm⟩
    · exact ⟨i,hi,h⟩
  obtain ⟨p,hp,hpu,hsep⟩ := unit_exposing_normal hne.choose_spec.1 hne.choose_spec.2 (hexp _ hu)
  obtain ⟨a,_,hua,_,hrep⟩ := complete_orthogonal_pair (hunit _ hu) (mem_unitSection.mp hp).2 hpu
  let S := G \ {u}
  let P (w : Space) := ⟪p,w⟫
  let A (w : Space) := ⟪a,w⟫
  let f (w : Space) := A w / P w
  have hpw (w : Space) (hw : w ∈ S) : 0 < P w := by
    change 0 < ⟪p,w⟫
    rw [real_inner_comm]
    exact hsep _ hw.1 hw.2
  have rep (w : Space) : cornerTangent u w = P w • p + A w • a := by
    unfold cornerTangent
    nth_rw 1 [hrep w]
    dsimp [P,A]
    abel
  have inj : Set.InjOn f S := by
    intro w hw v hv he
    have same : (P w)⁻¹ • cornerTangent u w = (P v)⁻¹ • cornerTangent u v := by
      rw [rep,rep,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
      simp only [inv_mul_cancel₀ (hpw w hw).ne', inv_mul_cancel₀ (hpw v hv).ne', one_smul,
        ← div_eq_inv_mul]
      exact congrArg (fun x : ℝ ↦ p + x • a) he
    by_contra hne'
    obtain ⟨l,hlw,hl⟩ := hexp _ hw.1
    obtain ⟨k,hkv,hk⟩ := hexp _ hv.1
    have hpos := hl u hu (Ne.symm hw.2)
    have hpos' := hk u hu (Ne.symm hv.2)
    have elim (l' : StrongDual ℝ Space) :
        (P w)⁻¹ * l' w - (P v)⁻¹ * l' v =
        ((P w)⁻¹ * ⟪u,w⟫ - (P v)⁻¹ * ⟪u,v⟫) * l' u := by
      have hh := congrArg l' same
      simp only [cornerTangent,map_smul,map_sub,smul_eq_mul] at hh
      linarith only [hh]
    have h1 := elim l
    have h2 := elim k
    rw [hlw, mul_zero, zero_sub] at h1
    rw [hkv, mul_zero, sub_zero] at h2
    have hneg := mul_neg_iff.mp (h1 ▸ neg_neg_of_pos (mul_pos (inv_pos.mpr (hpw _ hv)) (hl _ hv.1 (Ne.symm hne'))))
    have hplus := mul_pos_iff.mp (h2 ▸ mul_pos (inv_pos.mpr (hpw _ hw)) (hk _ hw.1 hne'))
    rcases hneg with h | h <;> rcases hplus with h' | h' <;> linarith [h.1,h.2,h'.1,h'.2]
  obtain ⟨b,hb,hbmin⟩ := Set.exists_min_image S f (hG.sdiff (t := {u})) hne
  obtain ⟨c,hc,hcmax⟩ := Set.exists_max_image S f (hG.sdiff (t := {u})) hne
  have hbc : b ≠ c := by
    intro h
    have hs : G ⊆ {u,b} := by
      intro w hw
      by_cases hw' : w = u
      · simp [hw']
      · have hws : w ∈ S := ⟨hw,hw'⟩
        have hwb := inj hws hb (le_antisymm (h ▸ hcmax _ hws) (hbmin _ hws))
        simp [hwb]
    have hh := ncard_le_ncard hs (by simp)
    rw [ncard_pair (Ne.symm hb.2)] at hh
    omega
  have hgap := lt_of_le_of_ne (hbmin _ hc) (fun he ↦ hbc (inj hb hc he))
  let l := innerSL ℝ a - f b • innerSL ℝ p
  let k := f c • innerSL ℝ p - innerSL ℝ a
  have hbase : P u = 0 := inner_eq_zero_symm.mp hpu
  have habase : A u = 0 := inner_eq_zero_symm.mp hua
  have lw (w : Space) : l w = A w - f b * P w := rfl
  have kw (w : Space) : k w = f c * P w - A w := rfl
  have expand' (w : Space) (hw : w ∈ S) : A w = f w * P w :=
    (div_mul_cancel₀ (A w) (hpw _ hw).ne').symm
  let B : LinkEdge G u := {
    v := b, mem := hb.1, ne := hb.2, l := l,
    base := by simp [lw, hbase, habase]
    tip := by rw [lw,expand' b hb, sub_self]
    strict := fun w hw hwu hwb ↦ by
      have hws : w ∈ S := ⟨hw,hwu⟩
      have hlt := lt_of_le_of_ne (hbmin _ hws) (fun he ↦ hwb (inj hb hws he).symm)
      rw [lw,expand' w hws]
      exact sub_pos.mpr (mul_lt_mul_of_pos_right hlt (hpw _ hws)) }
  let C : LinkEdge G u := {
    v := c, mem := hc.1, ne := hc.2, l := k,
    base := by simp [kw, hbase, habase]
    tip := by rw [kw,expand' c hc, sub_self]
    strict := fun w hw hwu hwc ↦ by
      have hws : w ∈ S := ⟨hw,hwu⟩
      have hlt := lt_of_le_of_ne (hcmax _ hws) (fun he ↦ hwc (inj hws hc he))
      rw [kw,expand' w hws]
      exact sub_pos.mpr (mul_lt_mul_of_pos_right hlt (hpw _ hws)) }
  refine ⟨B,C,hbc,fun w hw ↦ ?_⟩
  by_cases hwu : w = u
  · exact ⟨0,0,le_rfl,le_rfl, by simp [hwu,cornerTangent,hunit _ hu]⟩
  have hws : w ∈ S := ⟨hw,hwu⟩
  let q := (f w - f b) / (f c - f b)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (hbmin _ hws)) (sub_pos.mpr hgap).le
  have hq' : q ≤ 1 := (div_le_one (sub_pos.mpr hgap)).mpr (by linarith [hcmax _ hws])
  refine ⟨(1-q)*P w/P b, q*P w/P c, div_nonneg (mul_nonneg (sub_nonneg.mpr hq') (hpw _ hws).le)
    (hpw _ hb).le, div_nonneg (mul_nonneg hq (hpw _ hws).le) (hpw _ hc).le, ?_⟩
  change cornerTangent u w = _ • cornerTangent u b + _ • cornerTangent u c
  rw [rep,rep,rep,expand' w hws,expand' b hb,expand' c hc]
  have hmix : f w = (1-q)*f b + q*f c := by
    dsimp [q]
    field_simp [(sub_pos.mpr hgap).ne']
    ring
  match_scalars <;> field_simp [(hpw _ hb).ne', (hpw _ hc).ne']
  · ring
  · linear_combination P w * hmix

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

private theorem edge_direction {u : Space} (E : LinkEdge G u) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hu : u ∈ L.halfVertices) (hnu : 0 < ⟪L.n,u⟫) (hmu : 0 < ⟪L.m,u⟫)
    (hr : 0 < E.l L.r) (ht : 0 < E.l L.t) :
    0 < ⟪L.axis,E.v⟫ ∧
      (⟪L.axis,u⟫ * ⟪L.n,E.v⟫ < ⟪L.n,u⟫ * ⟪L.axis,E.v⟫ ∨
       ⟪L.axis,u⟫ * ⟪L.m,E.v⟫ < ⟪L.m,u⟫ * ⟪L.axis,E.v⟫) := by
  let v := E.v
  have coeff (w : Space) (hz : E.l w = 0) :
      0 = ⟪L.m,w⟫ / L.k * E.l L.r + ⟪L.n,w⟫ / L.k * E.l L.t + ⟪L.axis,w⟫ * E.l L.axis := by
    simpa only [map_add,map_smul,smul_eq_mul,hz] using congrArg E.l (L.coordinates_eq w)
  have he := coeff u E.base
  have he' := coeff v E.tip
  have huu : 0 < ⟪L.axis,u⟫ := hu.2
  have hl : E.l L.axis < 0 := by
    by_contra! h
    linarith [mul_nonneg huu.le h, mul_pos (div_pos hnu L.kpos) ht, mul_pos (div_pos hmu L.kpos) hr]
  have hn := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull E.mem)
  have hm := dual_on_link (mem_unitSection.mp L.hm).1 (ConvexCone.subset_hull E.mem)
  rw [real_inner_comm] at hn hm
  have hva : 0 < ⟪L.axis,v⟫ := by
    by_contra! h
    have h3 := mul_nonneg_of_nonpos_of_nonpos h hl.le
    have h1 := mul_nonneg (div_nonneg hm L.kpos.le) hr.le
    have h2 := mul_nonneg (div_nonneg hn L.kpos.le) ht.le
    have e1 : ⟪L.m,v⟫ / L.k = 0 := by
      apply (mul_eq_zero.mp (show ⟪L.m,v⟫ / L.k * E.l L.r = 0 by linarith)).resolve_right hr.ne'
    have e2 : ⟪L.n,v⟫ / L.k = 0 := by
      apply (mul_eq_zero.mp (show ⟪L.n,v⟫ / L.k * E.l L.t = 0 by linarith)).resolve_right ht.ne'
    have e3 : ⟪L.axis,v⟫ = 0 := (mul_eq_zero.mp (show ⟪L.axis,v⟫ * E.l L.axis = 0 by linarith)).resolve_right hl.ne
    have hcoord := L.coordinates_eq v
    simp only [e1,e2,e3,zero_smul,add_zero] at hcoord
    have hh : ‖v‖ = 1 := hunit _ E.mem
    simp [hcoord] at hh
  refine ⟨hva,?_⟩
  by_contra! h
  let s := ⟪L.axis,v⟫ / ⟪L.axis,u⟫
  let w := v - s • u
  have hs : 0 < s := div_pos hva huu
  have hw (p : Space) : ⟪p,w⟫ = ⟪p,v⟫ - s*⟪p,u⟫ := by simp [w, inner_sub_right, real_inner_smul_right]
  have hwa : ⟪L.axis,w⟫ = 0 := by rw [hw]; dsimp [s]; field_simp; ring
  have nonneg (p : Space) (hh : ⟪p,u⟫ * ⟪L.axis,v⟫ ≤ ⟪L.axis,u⟫ * ⟪p,v⟫) : 0 ≤ ⟪p,w⟫ := by
    rw [hw,sub_nonneg]
    dsimp [s]
    rw [div_mul_eq_mul_div, div_le_iff₀ huu]
    linarith
  have hnc := nonneg L.n h.1
  have hmc := nonneg L.m h.2
  have hlw : E.l w = 0 := by simp [w,v,map_sub,map_smul,E.tip,E.base]
  have z := coeff w hlw
  rw [hwa,zero_mul,add_zero] at z
  have hboth := (add_eq_zero_iff_of_nonneg (mul_nonneg (div_nonneg hmc L.kpos.le) hr.le)
    (mul_nonneg (div_nonneg hnc L.kpos.le) ht.le)).mp z.symm
  have hh := L.coordinates_eq w
  rw [(mul_eq_zero.mp hboth.1).resolve_right hr.ne', (mul_eq_zero.mp hboth.2).resolve_right ht.ne', hwa] at hh
  simp only [zero_smul,add_zero] at hh
  have hv : v = s • u := sub_eq_zero.mp hh
  have hnorm := congrArg norm hv
  rw [hunit _ E.mem,norm_smul,hunit _ hu.1,mul_one,Real.norm_eq_abs,abs_of_pos hs] at hnorm
  exact E.ne (by simpa [← hnorm] using hv)

private theorem wedge_cut_bound {f : StrongDual ℝ Space} {q w : Space}
    (hnq : 0 < ⟪L.n,q⟫) (hq : ‖q‖ = 1) (hfq : f q = 0) (hfr : 0 < f L.r)
    (hfw : 0 ≤ f w) (hnw : 0 ≤ ⟪L.n,w⟫) (hw : ‖w‖ = 1)
    (hcut : ⟪L.n,q⟫ * ⟪L.axis,w⟫ - ⟪L.axis,q⟫ * ⟪L.n,w⟫ = 0)
    {d : Space} {b : ℝ} (hb : 0 ≤ b) (h₁ : b < ⟪d,L.r⟫) (h₂ : b < ⟪d,q⟫) : b < ⟪d,w⟫ := by
  let s := ⟪L.n,w⟫ / ⟪L.n,q⟫
  let v := w - s • q
  have hs : 0 ≤ s := div_nonneg hnw hnq.le
  have hn : ⟪L.n,v⟫ = 0 := by simp [v, s, inner_sub_right, real_inner_smul_right, hnq.ne']
  have ha : ⟪L.axis,v⟫ = 0 := by
    simp only [v,s,inner_sub_right,real_inner_smul_right]
    field_simp
    linarith only [hcut]
  have he := L.expand v
  simp only [hn,ha,zero_smul,zero_add,add_zero] at he
  let t := ⟪L.r,v⟫
  have hv : 0 ≤ f v := by simpa [v,map_sub,map_smul,hfq] using hfw
  have hh : f v = t * f L.r := by
    conv_lhs => rw [he,map_smul]
    rfl
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left (hh ▸ hv) hfr
  have rep : w = t • L.r + s • q := sub_eq_iff_eq_add.mp he
  have hab := norm_add_le (t • L.r) (s • q)
  rw [← rep, hw, norm_smul, norm_smul, hq, L.runit] at hab
  simp only [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hs,mul_one] at hab
  rw [rep,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hmin := lt_min h₁ h₂
  have hleft := mul_nonneg ht (sub_nonneg.mpr (min_le_left ⟪d,L.r⟫ ⟪d,q⟫))
  have hright := mul_nonneg hs (sub_nonneg.mpr (min_le_right ⟪d,L.r⟫ ⟪d,q⟫))
  have hprod := mul_nonneg (hb.trans hmin.le) (sub_nonneg.mpr hab)
  linarith

end LinkLune

private theorem arc_ascent {b u d : Space} (hb : ‖b‖ = 1) (hu : ‖u‖ = 1)
    (hdb : 0 < ⟪d,b⟫) (hdu : 0 < ⟪d,u⟫) (hs : 0 < ⟪d,cornerTangent b u⟫) :
    ∃ q : Space, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ q = s • b + t • u ∧ ‖q‖ = 1 ∧ ⟪d,b⟫ < ⟪d,q⟫ := by
  let B := ⟪d,b⟫
  let U := ⟪d,u⟫
  let c := ⟪b,u⟫
  change 0 < B at hdb
  change 0 < U at hdu
  have hh : 0 < U - c*B := by simpa [U,c,B,cornerTangent,inner_sub_right,real_inner_smul_right] using hs
  have hpos : 0 < 2*B*(U-c*B) := mul_pos (mul_pos (by norm_num) hdb) hh
  have he := eventually_pos_linear_tilt (s := U^2-B^2) hpos.le (fun eq ↦ False.elim (hpos.ne' eq))
  have ep : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hgain⟩ := (ep.and he).exists
  let w := b + e • u
  have hdw : ⟪d,w⟫ = B + e*U := by simp [w,B,U,inner_add_right,real_inner_smul_right]
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,inner_zero_right] at hdw
    linarith [mul_pos he hdu]
  have hn := norm_pos_iff.mpr hw
  have hh' : ‖w‖ ^ 2 = 1 + 2 * e * c + e^2 := by
    simp [w,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
      hb,hu,real_inner_smul_right,c,sq_abs]
    ring
  refine ⟨‖w‖⁻¹ • w,‖w‖⁻¹,‖w‖⁻¹ * e,inv_pos.mpr hn,mul_pos (inv_pos.mpr hn) he,
    by simp [w,smul_add,smul_smul], by simp [norm_smul,hn.ne'], ?_⟩
  rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hn,hdw]
  change B * ‖w‖ < B + e * U
  have hsq : (B*‖w‖)^2 < (B+e*U)^2 := by
    rw [mul_pow,hh']
    nlinarith only [mul_pos he hgain]
  nlinarith [mul_nonneg hdb.le hn.le, mul_pos he hdu]

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

private theorem summit_closed {u : Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hu : u ∈ L.halfVertices)
    (hmin : ∀ w ∈ L.halfVertices, ⟪L.r+L.t,u⟫ ≤ ⟪L.r+L.t,w⟫) :
    closedShort G (L.r+L.t) u := by
  obtain ⟨p,_,hp⟩ := exists_interior_core hG ⟨u,hu.1⟩ hpointed hfull
  have htr : ⟪L.t,L.r⟫ = -L.c := (real_inner_comm _ _).trans L.rt_inner
  apply L.horizontal_min_closed hp hunit (by simp [inner_add_left,L.ra,L.ta]) _ _ _ hu hmin
  · simp [inner_add_left,L.runit,htr]
    linarith [L.chi]
  · simp [inner_add_left,L.tunit,L.rt_inner]
    linarith [L.chi]
  · intro n hn
    obtain ⟨g,hg,hgn,ha⟩ := (L.two_sided_contacts hG hunit hfull hskew n hn).1
    exact ⟨g,⟨hg,ha⟩,hgn⟩

private theorem fixed_mid_min {u : Space}
    (hmin : ∀ d ∈ segment ℝ L.r L.t, ∀ w ∈ L.halfVertices, ⟪d,u⟫ ≤ ⟪d,w⟫) :
    ∀ w ∈ L.halfVertices, ⟪L.r+L.t,u⟫ ≤ ⟪L.r+L.t,w⟫ := by
  intro w hw
  simp only [inner_add_left]
  exact add_le_add (hmin _ (left_mem_segment ..) _ hw) (hmin _ (right_mem_segment ..) _ hw)

/-- If the slope toward the selector at an adjacent vertex were positive, the edge would contain
an interior point with a larger dot product. Cutting through that point and an anchor leaves a
third short maximum on the far side of the cut. -/
private theorem edge_slope_nonpositive {u : Space} (E : LinkEdge G u)
    (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1) (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hu : u ∈ L.halfVertices) (hmin : ∀ w ∈ L.halfVertices, ⟪L.r+L.t,u⟫ ≤ ⟪L.r+L.t,w⟫)
    (hnu : 0 < ⟪L.n,u⟫) (hdu : 0 < ⟪L.r+L.t,u⟫) (hvb : 0 < ⟪L.axis,E.v⟫)
    (hor : ⟪L.axis,u⟫ * ⟪L.n,E.v⟫ < ⟪L.n,u⟫ * ⟪L.axis,E.v⟫) :
    ⟪L.r+L.t,cornerTangent E.v u⟫ ≤ 0 := by
  by_contra! h
  let d := L.r + L.t
  let b := E.v
  have huu : 0 < ⟪L.axis,u⟫ := hu.2
  have hdb := hdu.trans_le (hmin b ⟨E.mem,hvb⟩)
  obtain ⟨q,s,t,hs,ht,he,hq,hbq⟩ := arc_ascent (hunit _ E.mem) (hunit _ hu.1) hdb hdu h
  have dot (p : Space) : ⟪p,q⟫ = s*⟪p,b⟫ + t*⟪p,u⟫ := by rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hnb := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull E.mem)
  rw [real_inner_comm] at hnb
  have hnq : 0 < ⟪L.n,q⟫ := (dot _).symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg hs.le hnb) (mul_pos ht hnu)
  have haq : 0 < ⟪L.axis,q⟫ := (dot _).symm ▸ add_pos (mul_pos hs hvb) (mul_pos ht huu)
  let F := ⟪L.n,q⟫ • innerSL ℝ L.axis - ⟪L.axis,q⟫ • innerSL ℝ L.n
  have Fw (w : Space) : F w = ⟪L.n,q⟫ * ⟪L.axis,w⟫ - ⟪L.axis,q⟫ * ⟪L.n,w⟫ := rfl
  have Fb : 0 < F b := by rw [Fw,dot,dot]; nlinarith only [mul_pos ht (sub_pos.mpr hor)]
  have Fu : F u < 0 := by rw [Fw,dot,dot]; nlinarith only [mul_pos hs (sub_pos.mpr hor)]
  obtain ⟨⟨g,hg,hng,hag⟩,_⟩ := L.two_sided_contacts hG hunit hfull hskew L.n (by simp)
  have Fg : 0 < F g := by simpa [Fw,hng] using mul_pos hnq hag
  have hgr : g ≠ L.r := fun e ↦ hag.ne' (e ▸ inner_eq_zero_symm.mp L.ra)
  have hgd := L.side_witness_below_cut (hunit _ hg) hgr hng
  have hdr : ⟪d,L.r⟫ = 1-L.c := by
    simp [d,inner_add_left,L.runit,show ⟪L.t,L.r⟫ = -L.c from (real_inner_comm _ _).trans L.rt_inner,
      sub_eq_add_neg]
  let S := {w ∈ G | 0 < F w}
  obtain ⟨w,hw,hm⟩ := Set.exists_min_image S (fun z : Space ↦ ⟪d,z⟫) (hG.subset fun _ hw ↦ hw.1)
    (show S.Nonempty from ⟨b,E.mem,Fb⟩)
  have Fimplies {z : Space} (hz : z ∈ G) (hf : 0 < F z) : 0 < ⟪L.axis,z⟫ := by
    have hh := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull hz)
    rw [real_inner_comm] at hh
    rw [Fw] at hf
    exact pos_of_mul_pos_right (by linarith [mul_nonneg haq.le hh] : 0 < ⟪L.n,q⟫ * ⟪L.axis,z⟫) hnq.le
  have hwp := hdu.trans_le (hmin w ⟨hw.1,Fimplies hw.1 hw.2⟩)
  obtain ⟨p,_,hp⟩ := exists_interior_core hG ⟨u,hu.1⟩ hpointed hfull
  have hcw : closedShort G d w := by
    apply closedShort_of_side_min hunit hp F hw.1 hw.2 hwp.le (fun z hz hf ↦ hm z ⟨hz,hf⟩)
      (fun he' ↦ False.elim (hwp.ne' he'))
    intro z hz hF hz1
    have hnz := dual_on_link (mem_unitSection.mp L.hn).1 hz
    rw [real_inner_comm] at hnz
    apply L.wedge_cut_bound hnq hq (by simp [he,map_add,map_smul,E.tip,E.base])
      (edge_positive_anchor L E hG hunit hfull hskew hnu)
      (functional_on_link (fun _ hz' ↦ E.nonneg hz') hz) hnz hz1 hF hwp.le
    · rw [hdr]
      exact (hm g ⟨hg,Fg⟩).trans_lt hgd
    · exact (hm b ⟨E.mem,Fb⟩).trans_lt hbq
  have hcu := L.summit_closed hG hunit hpointed hfull hskew hu hmin
  obtain ⟨v,hv,hvm⟩ := L.reverseAxis.fixed_half_selector hG hunit hpointed hfull hskew
  have hcv := L.reverseAxis.summit_closed hG hunit hpointed hfull hskew hv (L.reverseAxis.fixed_mid_min hvm)
  have hvneg : ⟪L.axis,v⟫ < 0 := by simpa [reverseAxis] using hv.2
  have hwa := Fimplies hw.1 hw.2
  rcases skew_three_closed hG hpointed hfull hskew ((ConvexCone.hull ℝ G).add_mem L.rmem L.tmem)
    hcu hcw hcv with h' | h' | h'
  · exact Fu.not_gt (h' ▸ hw.2)
  · exact hvneg.not_gt (h' ▸ huu)
  · exact hvneg.not_gt (h' ▸ hwa)

end LinkLune

private theorem cone_add_two_weights {C : ConvexCone ℝ Space} {d b c : Space} {s t : ℝ}
    (hd : d ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d + s • b + t • c ∈ C := cone_add_nonnegative_smul (cone_add_nonnegative_smul hd hb hs) hc ht

private theorem unit_dot_lt_one {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ u) :
    ⟪u,v⟫ < 1 := by
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real,hv,hu,real_inner_comm] at hh
  linarith

private theorem corner_inner_formula {u : Space} (hu : ‖u‖ = 1) (v w : Space) :
    ⟪cornerTangent u v,cornerTangent u w⟫ = ⟪v,w⟫ - ⟪u,v⟫ * ⟪u,w⟫ := by
  simp only [cornerTangent,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  rw [show ⟪v,u⟫ = ⟪u,v⟫ from real_inner_comm _ _]
  ring

private theorem opposite_edge_tangent_pos {G : Set Space} {u : Space} (B C : LinkEdge G u)
    (hu : ‖u‖ = 1) (hb : ‖B.v‖ = 1) (hbu : 0 < ⟪u,B.v⟫) (hcu : 0 < ⟪u,C.v⟫)
    (hbad : ⟪cornerTangent u B.v,cornerTangent u C.v⟫ < 0) : 0 < ⟪C.v,cornerTangent B.v u⟫ := by
  rw [corner_inner_formula hu] at hbad
  rw [cornerTangent,inner_sub_right,real_inner_smul_right,
    show ⟪C.v,u⟫ = ⟪u,C.v⟫ from real_inner_comm _ _,
    show ⟪B.v,u⟫ = ⟪u,B.v⟫ from real_inner_comm _ _,
    show ⟪C.v,B.v⟫ = ⟪B.v,C.v⟫ from real_inner_comm _ _]
  have hlt := unit_dot_lt_one hu hb B.ne
  nlinarith only [mul_pos (sub_pos.mpr hlt) (mul_pos (show 0 < 1 + ⟪u,B.v⟫ by linarith) hcu),
    mul_neg_of_pos_of_neg hbu hbad]

private theorem at_edge_threshold {G : Set Space} {u y : Space} (B C : LinkEdge G u)
    (hu : ‖u‖ = 1) (hb : ‖B.v‖ = 1) (hc : ‖C.v‖ = 1)
    (hbu : 0 < ⟪u,B.v⟫) (hcu : 0 < ⟪u,C.v⟫) (hyu : 0 < ⟪y,u⟫)
    (hbad : ⟪cornerTangent u B.v,cornerTangent u C.v⟫ < 0)
    (hyb : ⟪y,cornerTangent B.v u⟫ = 0) (hyc : ⟪y,cornerTangent C.v u⟫ = 0) :
    0 < ⟪y,B.v⟫ ∧ 0 < ⟪y,cornerTangent u B.v⟫ ∧ 0 < ⟪y,cornerTangent B.v C.v⟫ := by
  rw [corner_inner_formula hu] at hbad
  rw [cornerTangent,inner_sub_right,real_inner_smul_right,
    show ⟪B.v,u⟫ = ⟪u,B.v⟫ from real_inner_comm _ _] at hyb
  rw [cornerTangent,inner_sub_right,real_inner_smul_right,
    show ⟪C.v,u⟫ = ⟪u,C.v⟫ from real_inner_comm _ _] at hyc
  have hp := pos_of_mul_pos_right (show 0 < ⟪u,B.v⟫ * ⟪y,B.v⟫ by linarith) hbu.le
  have hp' := pos_of_mul_pos_right (show 0 < ⟪u,C.v⟫ * ⟪y,C.v⟫ by linarith) hcu.le
  refine ⟨hp,?_,?_⟩
  · rw [cornerTangent,inner_sub_right,real_inner_smul_right]
    nlinarith only [mul_pos (sub_pos.mpr (unit_dot_lt_one hu hb B.ne))
      (show 0 < ⟪y,B.v⟫ + ⟪y,u⟫ by linarith),hyb]
  · rw [cornerTangent,inner_sub_right,real_inner_smul_right]
    have hlt := unit_dot_lt_one hu hc C.ne
    have hg : ⟪u,C.v⟫ * ⟪y,u⟫ < ⟪y,C.v⟫ := by
      nlinarith only [mul_pos (sub_pos.mpr hlt)
        (show 0 < ⟪y,C.v⟫ + ⟪y,u⟫ by linarith),hyc]
    have he := mul_neg_of_neg_of_pos hbad hp
    nlinarith only [he,hg,congrArg (fun z : ℝ ↦ ⟪u,C.v⟫ * z) hyb]

/-- At an obtuse corner, add nonnegative multiples of its two neighbors to the direction until
both neighbor-to-corner slopes vanish. A small shift toward the corner then makes all three
vertices strict short maxima. -/
private theorem corner_with_three_maxima {G : Set Space} {u d : Space}
    (B C : LinkEdge G u) (hbc : B.v ≠ C.v) (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1) (hexp : exposedRay G u) (hu : u ∈ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hspan : ∀ w ∈ G, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      cornerTangent u w = s • cornerTangent u B.v + t • cornerTangent u C.v)
    (hd : d ∈ ConvexCone.hull ℝ G) (hdu : 0 < ⟪d,u⟫) (hb : 0 < ⟪u,B.v⟫) (hc : 0 < ⟪u,C.v⟫)
    (hdb : ⟪d,cornerTangent B.v u⟫ ≤ 0) (hdc : ⟪d,cornerTangent C.v u⟫ ≤ 0) :
    0 ≤ ⟪cornerTangent u B.v,cornerTangent u C.v⟫ := by
  by_contra! hbad
  have hbad' : ⟪cornerTangent u C.v,cornerTangent u B.v⟫ < 0 := by rwa [real_inner_comm]
  have hpos := opposite_edge_tangent_pos B C (hunit _ hu) (hunit _ B.mem) hb hc hbad
  have hpos' := opposite_edge_tangent_pos C B (hunit _ hu) (hunit _ C.mem) hc hb hbad'
  let s := -⟪d,cornerTangent C.v u⟫ / ⟪B.v,cornerTangent C.v u⟫
  let t := -⟪d,cornerTangent B.v u⟫ / ⟪C.v,cornerTangent B.v u⟫
  let y := d + s • B.v + t • C.v
  have hs : 0 ≤ s := div_nonneg (neg_nonneg.mpr hdc) hpos'.le
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hdb) hpos.le
  have hy : y ∈ ConvexCone.hull ℝ G := cone_add_two_weights hd (ConvexCone.subset_hull B.mem)
    (ConvexCone.subset_hull C.mem) hs ht
  have hp (w : Space) (hw : ‖w‖ = 1) : ⟪w,cornerTangent w u⟫ = 0 := by
    simp [cornerTangent,inner_sub_right,real_inner_smul_right,hw]
  have hyb : ⟪y,cornerTangent B.v u⟫ = 0 := by
    simp [y,inner_add_left,real_inner_smul_left,hp _ (hunit _ B.mem),t,hpos.ne']
  have hyc : ⟪y,cornerTangent C.v u⟫ = 0 := by
    simp [y,inner_add_left,real_inner_smul_left,hp _ (hunit _ C.mem),s,hpos'.ne']
  have hyu : 0 < ⟪y,u⟫ := by
    simp only [y,inner_add_left,real_inner_smul_left]
    rw [real_inner_comm B.v u] at hb
    rw [real_inner_comm C.v u] at hc
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hdu (mul_nonneg hs hb.le)) (mul_nonneg ht hc.le)
  obtain ⟨hybv,hybu,hybc⟩ := at_edge_threshold B C (hunit _ hu) (hunit _ B.mem) (hunit _ C.mem)
    hb hc hyu hbad hyb hyc
  obtain ⟨hycv,hycu,hycb⟩ := at_edge_threshold C B (hunit _ hu) (hunit _ C.mem) (hunit _ B.mem)
    hc hb hyu hbad' hyc hyb
  have hybase : shortMaximum G y u := by
    refine ⟨hu,hyu,fun w hw hne ↦ ?_⟩
    obtain ⟨a,b,ha,hb',he⟩ := hspan w hw
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rcases ha.eq_or_lt with hz | hpos''
    · have hbn : b ≠ 0 := fun h ↦ exposed_contact_tangent_ne hexp hw hne
        (by simpa [← hz,h] using he)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hybu.le) (mul_pos (lt_of_le_of_ne hb' hbn.symm) hycu)
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos'' hybu) (mul_nonneg hb' hycu.le)
  have shortEdge (P Q : LinkEdge G u)
      (hsp : ∀ w ∈ G, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ cornerTangent u w =
        a • cornerTangent u P.v + b • cornerTangent u Q.v)
      (hyv : 0 < ⟪y,P.v⟫) (hyself : ⟪y,cornerTangent P.v u⟫ = 0)
      (hother : 0 < ⟪y,cornerTangent P.v Q.v⟫) (hshort : 0 < ⟪u,P.v⟫) :
      ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (y + e • u) P.v := by
    let l := innerSL ℝ y - ⟪y,P.v⟫ • innerSL ℝ P.v
    have lv (w : Space) : l w = ⟪y,cornerTangent P.v w⟫ := by
      change ⟪y,w⟫ - ⟪y,P.v⟫ * ⟪P.v,w⟫ = _
      rw [cornerTangent,inner_sub_right,real_inner_smul_right,mul_comm]
    have lbase : l u = 0 := (lv _).trans hyself
    have ltip : l P.v = 0 := by
      rw [lv]; simp [cornerTangent,hunit _ P.mem]
    have hbot : 0 < ⟪u,cornerTangent P.v u⟫ := by
      rw [cornerTangent,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit _ hu,
        show ⟪P.v,u⟫ = ⟪u,P.v⟫ from real_inner_comm _ _]
      nlinarith [mul_pos (sub_pos.mpr (unit_dot_lt_one (hunit _ hu) (hunit _ P.mem) P.ne))
        (show 0 < 1 + ⟪u,P.v⟫ by linarith)]
    have happly (k : StrongDual ℝ Space) (hk : k u = 0) (w : Space) :
        k (cornerTangent u w) = k w := by simp [cornerTangent,map_sub,map_smul,hk]
    have hslopes : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ w ∈ G \ {P.v}, 0 < ⟪y + e • u,cornerTangent P.v w⟫ := by
      rw [(hG.sdiff (t := {P.v})).eventually_all]
      intro w hw
      simp only [inner_add_left,real_inner_smul_left]
      by_cases he : w = u
      · subst w
        exact eventually_pos_linear_tilt hyself.ge (fun _ ↦ hbot)
      obtain ⟨a,b,_,hb',heq⟩ := hsp w hw.1
      have hm (k : StrongDual ℝ Space) (hk : k u = 0) (hk' : k P.v = 0) : k w = b * k Q.v := by
        have h := congrArg k heq
        simpa [map_add,map_smul,happly k hk,hk'] using h
      have hbn : 0 < b := lt_of_le_of_ne hb' fun e ↦ by
        have h := P.strict w hw.1 he hw.2
        rw [hm P.l P.base P.tip, ← e,zero_mul] at h
        exact h.false
      have hlpos : 0 < ⟪y,cornerTangent P.v w⟫ := by
        rw [← lv,hm l lbase ltip,lv]
        exact mul_pos hbn hother
      exact eventually_pos_linear_tilt hlpos.le (fun e ↦ False.elim (hlpos.ne' e))
    filter_upwards [hslopes,self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e h he
    exact ⟨P.mem,by rw [inner_add_left, real_inner_smul_left]; exact add_pos hyv (mul_pos he hshort),
      fun _ hw hn ↦ h _ ⟨hw,hn⟩⟩
  have hsp' (w : Space) (hw : w ∈ G) := hspan w hw
  have hrev : ∀ w ∈ G, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ cornerTangent u w =
      a • cornerTangent u C.v + b • cornerTangent u B.v := by
    intro w hw
    obtain ⟨a,b,ha,hb',he⟩ := hsp' w hw
    exact ⟨b,a,hb',ha,he.trans (add_comm _ _)⟩
  have hkeep : ∀ᶠ e : ℝ in 𝓝[>] 0, shortMaximum G (y + e • u) u := by
    have hcont : Continuous (fun e : ℝ ↦ y + e • u) := by fun_prop
    have hh : ∀ᶠ e : ℝ in 𝓝 0, shortMaximum G (y + e • u) u :=
      hcont.continuousAt ((isOpen_short_link hG hu).mem_nhds (by simpa using hybase))
    exact hh.filter_mono nhdsWithin_le_nhds
  have hep : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,h₁,h₂,h₃⟩ := (hep.and (hkeep.and ((shortEdge B C hspan hybv hyb hybc hb).and
    (shortEdge C B hrev hycv hyc hycb hc)))).exists
  exact (skewLink_on_hull hG hfull hskew ((ConvexCone.hull ℝ G).add_mem hy
    ((ConvexCone.hull ℝ G).smul_mem he (ConvexCone.subset_hull hu))) h₁ h₂ h₃).elim
    B.ne.symm (fun hh ↦ hh.elim C.ne.symm hbc)

namespace LinkLune

variable {G : Set Space} (L : LinkLune G)

theorem half_selector_nonobtuse {u : Space} (hG : G.Finite) (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hexp : ∀ w ∈ G, exposedRay G w) (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty) (hskew : skewLink G)
    (hu : u ∈ L.halfVertices)
    (hmin : ∀ d ∈ segment ℝ L.r L.t, ∀ w ∈ L.halfVertices, ⟪d,u⟫ ≤ ⟪d,w⟫) :
    nonobtuse G u := by
  have hn := dual_on_link (mem_unitSection.mp L.hn).1 (ConvexCone.subset_hull hu.1)
  have hm := dual_on_link (mem_unitSection.mp L.hm).1 (ConvexCone.subset_hull hu.1)
  rw [real_inner_comm] at hn hm
  rcases hn.eq_or_lt with hz | hn
  · exact L.anchor_face_selector_nonobtuse hG hunit hpointed hfull hskew hu hz.symm
      (hmin _ (left_mem_segment ..))
  rcases hm.eq_or_lt with hz | hm
  · exact L.swapSupports.anchor_face_selector_nonobtuse hG hunit hpointed hfull hskew hu hz.symm
      (hmin _ (right_mem_segment ..))
  let d := L.r+L.t
  have hdr : ⟪d,L.r⟫ = 1-L.c := by
    simp [d,inner_add_left,L.runit,show ⟪L.t,L.r⟫ = -L.c from (real_inner_comm _ _).trans L.rt_inner,
      sub_eq_add_neg]
  have hdt : ⟪d,L.t⟫ = 1-L.c := by simp [d,inner_add_left,L.tunit,L.rt_inner]; ring
  have hdu : 0 < ⟪d,u⟫ := by
    conv_rhs => rw [L.coordinates_eq u]
    simp only [inner_add_right,real_inner_smul_right,hdr,hdt]
    have hda : ⟪d,L.axis⟫ = 0 := by simp [d,inner_add_left,L.ta,L.ra]
    rw [hda,mul_zero,add_zero]
    exact add_pos (mul_pos (div_pos hm L.kpos) (sub_pos.mpr L.chi))
      (mul_pos (div_pos hn L.kpos) (sub_pos.mpr L.chi))
  have hedge (E : LinkEdge G u) : 0 < ⟪u,E.v⟫ ∧ ⟪d,cornerTangent E.v u⟫ ≤ 0 := by
    have hr := edge_positive_anchor L E hG hunit hfull hskew hn
    have ht := edge_positive_anchor L.swapSupports E hG hunit hfull hskew hm
    obtain ⟨ha,hor⟩ := L.edge_direction E hunit hu hn hm hr ht
    refine ⟨L.positive_half_inner (acute (L := L) hG hunit hpointed hfull hskew)
      (ConvexCone.subset_hull hu.1) (ConvexCone.subset_hull E.mem) (mul_pos hu.2 ha),?_⟩
    rcases hor with h | h
    · exact L.edge_slope_nonpositive E hG hunit hpointed hfull hskew hu (L.fixed_mid_min hmin) hn hdu ha h
    · have hmin' : ∀ w ∈ L.swapSupports.halfVertices, ⟪L.t+L.r,u⟫ ≤ ⟪L.t+L.r,w⟫ := by
        change ∀ w ∈ L.halfVertices, ⟪L.t+L.r,u⟫ ≤ ⟪L.t+L.r,w⟫
        rw [add_comm L.t L.r]
        exact L.fixed_mid_min hmin
      simpa only [swapSupports,add_comm L.t L.r] using
        L.swapSupports.edge_slope_nonpositive E hG hunit hpointed hfull hskew hu hmin' hm
          (by simpa only [swapSupports,add_comm L.t L.r] using hdu) ha h
  obtain ⟨B,C,hbc,hspan⟩ := tangent_slope_extrema hG hunit hexp hfull hu.1
  obtain ⟨hb,hbs⟩ := hedge B
  obtain ⟨hc,hcs⟩ := hedge C
  have H := corner_with_three_maxima B C hbc hG hunit (hexp _ hu.1) hu.1 hfull hskew hspan
    ((ConvexCone.hull ℝ G).add_mem L.rmem L.tmem) hdu hb hc hbs hcs
  intro w hw v hv
  obtain ⟨a,b,ha,hb',he⟩ := hspan w hw
  obtain ⟨a',b',ha',hb'',he'⟩ := hspan v hv
  rw [he,he']
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  have H' : 0 ≤ ⟪cornerTangent u C.v,cornerTangent u B.v⟫ := by rwa [real_inner_comm]
  exact add_nonneg (add_nonneg (mul_nonneg ha' (mul_nonneg ha real_inner_self_nonneg))
    (mul_nonneg ha' (mul_nonneg hb' H'))) (add_nonneg (mul_nonneg hb'' (mul_nonneg ha H))
    (mul_nonneg hb'' (mul_nonneg hb' real_inner_self_nonneg)))

end LinkLune

theorem skewLink_classification {G : Set Space} (hG : G.Finite)
    (hunit : ∀ w ∈ G, ‖w‖ = 1)
    (hexp : ∀ w ∈ G, exposedRay G w)
    (hpointed : 0 ∉ convexHull ℝ G)
    (hfull : (interior (ConvexCone.hull ℝ G : Set Space)).Nonempty)
    (hskew : skewLink G) :
    ∃ u₁ ∈ G, ∃ u₂ ∈ G,
      u₁ ≠ u₂ ∧
      nonobtuse G u₁ ∧ nonobtuse G u₂ ∧
      (∀ w ∈ G, nonobtuse G w → w = u₁ ∨ w = u₂) ∧
      (∀ w ∈ G, 0 < ⟪w, u₁⟫ ∨ 0 < ⟪w, u₂⟫) ∧
      ⟪u₁, u₂⟫ < 0 ∧
      (∀ d ∈ ConvexCone.hull ℝ G, (∀ w ∈ G, 0 < ⟪w, d⟫) ↔ 0 < ⟪u₁, d⟫ ∧ 0 < ⟪u₂, d⟫) ∧
      (∀ d ∈ ConvexCone.hull ℝ G, 0 < ⟪d, u₁ + u₂⟫) := by
  obtain ⟨L⟩ := exists_minimum_link_lune hG hexp hpointed hfull
  obtain ⟨u,hu,hum⟩ := L.fixed_half_selector hG hunit hpointed hfull hskew
  obtain ⟨v,hv,hvm⟩ := L.reverseAxis.fixed_half_selector hG hunit hpointed hfull hskew
  have hvneg : ⟪L.axis,v⟫ < 0 := by simpa [LinkLune.reverseAxis] using hv.2
  have hne : u ≠ v := fun h ↦ hvneg.not_gt (h ▸ hu.2)
  exact skewLink_classification_of_selectors hG hunit hexp hpointed hfull hskew hu.1 hv.1 hne
    (L.half_selector_nonobtuse hG hunit hexp hpointed hfull hskew hu hum)
    (L.reverseAxis.half_selector_nonobtuse hG hunit hexp hpointed hfull hskew hv hvm)
    (L.half_selector_cover hG hunit hexp hpointed hfull hskew hu hv)

end OMA.TenNormals

namespace OMA.TenNormals

open scoped RealInnerProductSpace

private theorem count_positive_pairs {V : Type*} [Fintype V] (f : V × Fin 2 → Prop)
    [DecidablePred f] (h : ∀ v, f (v, 0) ∨ f (v, 1)) :
    (∑ p, if f p then 1 else 0 : ℕ) =
    Fintype.card V + ∑ v, if f (v, 0) ∧ f (v, 1) then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  calc
    _ = ∑ v : V, (1 + if f (v, 0) ∧ f (v, 1) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases h v with ha | hb
      · by_cases hb : f (v, 1) <;> simp [ha, hb]
      · by_cases ha : f (v, 0) <;> simp [ha, hb]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Count positive incidences of a graph of degree two, first by vertex, then by edge.
A double-positive vertex is a marked-cycle maximum, and a double-positive edge has an interior foot. -/
theorem marked_pair_count {V E : Type*} [Fintype V] [Fintype E]
    (inc : V × Fin 2 ≃ E × Fin 2) (f : E × Fin 2 → Prop) [DecidablePred f]
    (hv : ∀ v, f (inc (v, 0)) ∨ f (inc (v, 1))) (he : ∀ e, f (e, 0) ∨ f (e, 1)) :
    (∑ v, if f (inc (v, 0)) ∧ f (inc (v, 1)) then 1 else 0 : ℕ) =
      ∑ e, if f (e, 0) ∧ f (e, 1) then 1 else 0 := by
  have hc := Fintype.card_congr inc
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hvn := count_positive_pairs (fun p ↦ f (inc p)) hv
  have hen := count_positive_pairs f he
  have hsum := Equiv.sum_comp inc (fun p ↦ if f p then (1 : ℕ) else 0)
  omega

theorem outgoing_edge_products {v w y : Space} (h : v ≠ w) :
    0 < ⟪y - v, w - v⟫ ∨ 0 < ⟪y - w, v - w⟫ := by
  have hrev : v - w = -(w - v) := by abel
  have hsum : (y - v) - (y - w) = w - v := by abel
  have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr h.symm)
  rw [hrev, inner_neg_right]
  have hid := inner_sub_left (𝕜 := ℝ) (y - v) (y - w) (w - v)
  rw [hsum] at hid
  by_cases hp : 0 < ⟪y - v, w - v⟫
  · exact Or.inl hp
  · right
    linarith

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped RealInnerProductSpace Classical

private theorem perp_add (u a b : Space) :
    cornerTangent u (a + b) = cornerTangent u a + cornerTangent u b := by
  simp only [cornerTangent, inner_add_right, add_smul]
  abel

private theorem perp_smul (t : ℝ) (u a : Space) :
    cornerTangent u (t • a) = t • cornerTangent u a := by
  simp [cornerTangent, real_inner_smul_right, smul_sub, smul_smul]

private theorem perp_self {u : Space} (hu : ‖u‖ = 1) : cornerTangent u u = 0 := by
  simp [cornerTangent, hu]

private theorem perp_flip (u a : Space) : cornerTangent (-u) a = cornerTangent u a := by
  simp [cornerTangent]

private theorem perp_orthogonal {u : Space} (hu : ‖u‖ = 1) (a : Space) :
    ⟪u, cornerTangent u a⟫ = 0 := by
  simp [cornerTangent, inner_sub_right, real_inner_smul_right, hu]

private theorem perp_inner {u : Space} (hu : ‖u‖ = 1) (a b : Space) :
    ⟪cornerTangent u a, cornerTangent u b⟫ = ⟪a, cornerTangent u b⟫ := by
  change ⟪a - ⟪u,a⟫ • u, cornerTangent u b⟫ = _
  rw [inner_sub_left, real_inner_smul_left, perp_orthogonal hu, mul_zero, sub_zero]

private theorem nonnegative_perp_on_hull {G : Set Space} {u b : Space}
    (h : ∀ a ∈ G, 0 ≤ ⟪cornerTangent u a,b⟫) :
    ∀ a ∈ ConvexCone.hull ℝ G, 0 ≤ ⟪cornerTangent u a,b⟫ := by
  let C : ConvexCone ℝ Space := {
    carrier := {a | 0 ≤ ⟪cornerTangent u a,b⟫}
    smul_mem' := fun t ht a ha ↦ by
      change 0 ≤ ⟪cornerTangent u (t • a), b⟫
      rw [perp_smul, real_inner_smul_left]
      exact mul_nonneg ht.le ha
    add_mem' := fun a ha c hc ↦ by
      change 0 ≤ ⟪cornerTangent u (a+c), b⟫
      rw [perp_add, inner_add_left]
      exact add_nonneg ha hc }
  exact fun _ ha ↦ (ConvexCone.hull_min (C := C) h) ha

theorem nonobtuse_cone_iff {G : Set Space} {u : Space} :
    nonobtuse G u ↔ nonobtuse (ConvexCone.hull ℝ G : Set Space) u := by
  constructor
  · intro h a ha b hb
    apply nonnegative_perp_on_hull (a := a) _ ha
    intro x hx
    rw [real_inner_comm]
    exact nonnegative_perp_on_hull (fun w hw ↦ (real_inner_comm _ _).ge.trans' (h x hx w hw)) b hb
  · intro h a ha b hb
    exact h a (ConvexCone.subset_hull ha) b (ConvexCone.subset_hull hb)

theorem nonobtuse_vertex_iff {s : Set Space} (hs : s.Finite) {v u : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty) :
    nonobtuse (vertexLinkRays s v) u ↔
      ∀ a ∈ s, ∀ b ∈ s, 0 ≤ ⟪cornerTangent u (a-v), cornerTangent u (b-v)⟫ := by
  have hc := (vertexLinkRays_spec hs hv hn).2.2.2.2.1
  rw [nonobtuse_cone_iff, hc, ← nonobtuse_cone_iff]
  constructor
  · intro h a ha b hb
    by_cases ea : a = v
    · simp [ea, cornerTangent]
    by_cases eb : b = v
    · simp [eb, cornerTangent]
    exact h _ ⟨a,⟨ha,ea⟩,rfl⟩ _ ⟨b,⟨hb,eb⟩,rfl⟩
  · rintro h _ ⟨a,⟨ha,_⟩,rfl⟩ _ ⟨b,⟨hb,_⟩,rfl⟩
    exact h a ha b hb

private theorem perp_shift {u v w : Space} (hu : ‖u‖ = 1) {r : ℝ} (hd : w-v = r • u)
    (a : Space) : cornerTangent (-u) (a-w) = cornerTangent u (a-v) := by
  rw [perp_flip, show a-w = (a-v) + (-r) • u by rw [neg_smul, ← hd]; abel,
    perp_add, perp_smul, perp_self hu, smul_zero, add_zero]

/-- Testing the transverse wedge at the opposite end gives the same mark. -/
theorem nonobtuse_at_opposite_endpoint {s : Set Space} (hs : s.Finite) {v w : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hw : IsExposed ℝ (convexHull ℝ s) {w})
    (hn : (interior (convexHull ℝ s)).Nonempty) (hne : w ≠ v) :
    nonobtuse (vertexLinkRays s v) (‖w-v‖⁻¹ • (w-v)) ↔
    nonobtuse (vertexLinkRays s w) (‖v-w‖⁻¹ • (v-w)) := by
  let u := ‖w-v‖⁻¹ • (w-v)
  have hlen : ‖w-v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hlen]
  have hd : w-v = ‖w-v‖ • u := by simp [u,smul_smul,hlen]
  have hrev : ‖v-w‖⁻¹ • (v-w) = -u := by rw [norm_sub_rev, ← smul_neg, neg_sub]
  rw [nonobtuse_vertex_iff hs hv hn, nonobtuse_vertex_iff hs hw hn, hrev]
  simp only [perp_shift hu hd]
  rfl

theorem two_marked_rays {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hsk : skewLink (vertexLinkRays s v)) :
    {u ∈ vertexLinkRays s v | nonobtuse (vertexLinkRays s v) u}.ncard = 2 := by
  obtain ⟨hfin, hunit, hexp, hpoint, _, hfull⟩ := vertexLinkRays_spec hs hv hn
  obtain ⟨u,hu,w,hw,hne,hum,hwm,hall,_⟩ :=
    skewLink_classification hfin hunit hexp hpoint hfull hsk
  have eq : {a ∈ vertexLinkRays s v | nonobtuse (vertexLinkRays s v) a} = {u,w} := by
    ext x
    exact ⟨fun h ↦ hall _ h.1 h.2, fun h ↦ by
      rcases h with rfl | h
      · exact ⟨hu,hum⟩
      · exact (mem_singleton_iff.mp h) ▸ And.intro hw hwm⟩
  rw [eq,ncard_pair hne]

theorem leastFace_open_edge {s : Set Space} (hs : s.Finite) {v w q : Space}
    (hE : IsExposed ℝ (convexHull ℝ s) (segment ℝ v w)) (hq : q ∈ openSegment ℝ v w) :
    leastFace (convexHull ℝ s) q = segment ℝ v w := by
  have hv := hE.subset (left_mem_segment ℝ v w)
  have hw := hE.subset (right_mem_segment ℝ v w)
  have hm := openSegment_subset_segment ℝ v w hq
  have hl := leastFace_exposed hs (hE.subset hm)
  have hqL := mem_leastFace (convexHull ℝ s) q
  exact Subset.antisymm (leastFace_subset hE hm)
    ((hl.convex (convex_convexHull _ _)).segment_subset
      (hl.isExtreme.left_mem_of_mem_openSegment hv hw hqL hq)
      (hl.isExtreme.right_mem_of_mem_openSegment hv hw hqL hq))

private theorem strict_product_at_interior {s : Set Space} {v y k : Space}
    (hy : y ∈ interior (convexHull ℝ s)) (hk : k ≠ 0)
    (h : ∀ a ∈ s, 0 ≤ ⟪a-v,k⟫) : 0 < ⟪y-v,k⟫ := by
  let f := innerSL ℝ k
  have hb : convexHull ℝ s ⊆ {a | f v ≤ f a} := by
    apply convexHull_min _ (convex_halfSpace_ge f.toLinearMap.isLinear _)
    intro a ha
    have hh := h a ha
    rwa [real_inner_comm, inner_sub_right, sub_nonneg] at hh
  have hyP := interior_subset hy
  rw [real_inner_comm, inner_sub_right, sub_pos]
  change f v < f y
  refine lt_of_le_of_ne (hb hyP) ?_
  intro he
  have hm : IsMinOn f (convexHull ℝ s) y := fun a ha ↦ he ▸ hb ha
  have hz := (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hy)).hasFDerivAt_eq_zero f.hasFDerivAt
  have eq := congrArg (fun l : StrongDual ℝ Space ↦ l k) hz
  exact (real_inner_self_pos.mpr hk).ne' eq

/-- At a marked edge a perpendicular foot strictly between its endpoints is a strict normal. -/
theorem marked_edge_foot_strict {s : Set Space} [Finite s] {v w y q : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hne : w ≠ v)
    (hedge : segment ℝ v w ∈ polygonEdges (convexHull ℝ s))
    (hmark : nonobtuse (vertexLinkRays s v) (‖w-v‖⁻¹ • (w-v)))
    (hy : y ∈ interior (convexHull ℝ s)) (hq : q ∈ openSegment ℝ v w)
    (hperp : ⟪y-q,w-v⟫ = 0) : strictNormal (convexHull ℝ s) y q := by
  have hE := hedge.1
  let u := ‖w-v‖⁻¹ • (w-v)
  let E := segment ℝ v w
  have hlen : ‖w-v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hlen]
  have hline (x : Space) (hx : x ∈ E) : ∃ t : ℝ, x-v = t • (w-v) := by
    obtain ⟨a,b,_,_,hab,rfl⟩ := hx
    refine ⟨b,?_⟩
    rw [show a = 1-b by linarith]
    module
  have hqE : q ∈ E := openSegment_subset_segment ℝ v w hq
  have hqP := hE.subset hqE
  have hproper : E ≠ convexHull ℝ s := by
    have hdim := affineDim_full (s := s) ⟨y,hy⟩
    intro he
    have hs : affineDim E = 1 := hedge.2
    rw [he, hdim] at hs
    omega
  have hqy : q ≠ y := fun he ↦ proper_face_excludes_interior hE hproper hqE (he ▸ hy)
  have hl := leastFace_open_edge s.toFinite hE hq
  have hqu : ⟪y-q,u⟫ = 0 := by simp [u,real_inner_smul_right,hperp]
  obtain ⟨c,hc⟩ := hline q hqE
  have ortho (x : Space) (hx : x ∈ E) : ⟪y-q,x-q⟫ = 0 := by
    obtain ⟨a,ha⟩ := hline x hx
    rw [show x-q = (a-c) • (w-v) by rw [sub_smul, ← ha, ← hc]; abel,
      real_inner_smul_right,hperp,mul_zero]
  apply strictNormal_of_strictOutside hqP hqy (hl.symm ▸ ortho)
  intro x hx hxL
  let k := cornerTangent u (x-v)
  have hkn : k ≠ 0 := by
    intro hz
    obtain ⟨f,hf⟩ := hE ⟨v,left_mem_segment ℝ v w⟩
    change E = f.toExposed (convexHull ℝ s) at hf
    have hvF : v ∈ E := left_mem_segment ℝ v w
    have hwF : w ∈ E := right_mem_segment ℝ v w
    rw [hf] at hvF hwF
    have he : f w = f v := le_antisymm (hvF.2 w hwF.1) (hwF.2 v hvF.1)
    have hfu : f u = 0 := by simp [u,map_sub,he]
    have hxv := sub_eq_zero.mp (show x-v - ⟪u,x-v⟫ • u = 0 from hz)
    have hfx := congrArg f hxv
    simp only [map_sub,map_smul,hfu,smul_zero,sub_eq_zero] at hfx
    apply hxL
    rw [hl]
    change x ∈ E
    rw [hf]
    exact ⟨subset_convexHull ℝ _ hx,fun a ha ↦ hfx.symm ▸ hvF.2 a ha⟩
  have pos := strict_product_at_interior (v := v) hy hkn (fun a ha ↦
    (perp_inner hu (a-v) (x-v)) ▸ (nonobtuse_vertex_iff s.toFinite hv ⟨y,hy⟩).mp hmark a ha x hx)
  have hku : ⟪w-v,k⟫ = 0 := by
    have hd : w-v = ‖w-v‖ • u := by simp [u,smul_smul,hlen]
    rw [hd,real_inner_smul_left,perp_orthogonal hu,mul_zero]
  have hres : ⟪y-q,k⟫ = ⟪y-v,k⟫ := by
    rw [show y-q = (y-v) - (q-v) by abel,inner_sub_left,hc,real_inner_smul_left,hku,mul_zero,sub_zero]
  change ⟪y-q,q⟫ < ⟪y-q,x⟫
  rw [← sub_pos, ← inner_sub_right]
  have h : ⟪y-q,x-q⟫ = ⟪y-q,k⟫ := by
    change _ = ⟪y-q,(x-v) - ⟪u,x-v⟫ • u⟫
    rw [show x-q = (x-v) - (q-v) by abel]
    simp only [inner_sub_right, real_inner_smul_right, hqu, mul_zero, sub_zero]
    have hc0 : ⟪y-q,q⟫ - ⟪y-q,v⟫ = 0 := by
      rw [← inner_sub_right, hc, real_inner_smul_right,hperp,mul_zero]
    rw [hc0,sub_zero]
  rwa [h,hres]

/-- The two inward facet normals have the opposite angle test to the
two unit boundary rays of a transverse section. -/
theorem inward_normals_pairing {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪cornerTangent a b,cornerTangent b a⟫ = -⟪a,b⟫ * (1 - ⟪a,b⟫ ^ 2) := by
  simp only [cornerTangent,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,ha,hb,one_pow,real_inner_comm b a]
  ring

theorem weakly_acute_iff_inward_normals {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h₁ : -1 < ⟪a,b⟫) (h₂ : ⟪a,b⟫ < 1) :
    0 ≤ ⟪a,b⟫ ↔ ⟪cornerTangent a b,cornerTangent b a⟫ ≤ 0 := by
  rw [inward_normals_pairing ha hb]
  have pos : 0 < 1 - ⟪a,b⟫ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h₂) (by linarith : 0 < 1 + ⟪a,b⟫)]
  constructor
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) pos.le
  · intro h
    by_contra! hn
    exact h.not_gt (mul_pos (neg_pos.mpr hn) pos)

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

/-- A functional strictly positive on all but one generating ray stays positive
on the generated cone off that ray. -/
theorem cone_strict_except_ray {G : Set Space} {u : Space} {f : StrongDual ℝ Space}
    (hu : f u = 0) (hpos : ∀ w ∈ G, w ≠ u → 0 < f w) {x : Space}
    (hx : x ∈ ConvexCone.hull ℝ G) : 0 < f x ∨ ∃ t : ℝ, 0 < t ∧ x = t • u := by
  let C : ConvexCone ℝ Space := {
    carrier := {x | 0 < f x ∨ ∃ t : ℝ, 0 < t ∧ x = t • u}
    smul_mem' := fun t ht x hx ↦ by
      change 0 < f (t • x) ∨ _
      rcases hx with hp | ⟨r,hr,rfl⟩
      · exact Or.inl (by simpa using mul_pos ht hp)
      · exact Or.inr ⟨t*r,mul_pos ht hr,smul_smul _ _ _⟩
    add_mem' := fun x hx y hy ↦ by
      change 0 < f (x+y) ∨ _
      rcases hx with hx | ⟨r,hr,rfl⟩ <;> rcases hy with hy | ⟨t,ht,rfl⟩
      · exact Or.inl (by simpa using add_pos hx hy)
      · exact Or.inl (by simpa [hu] using hx)
      · exact Or.inl (by simpa [hu] using hy)
      · exact Or.inr ⟨r+t,add_pos hr ht,(add_smul _ _ _).symm⟩ }
  apply ConvexCone.hull_min (C := C) _ hx
  intro w hw
  by_cases he : w = u
  · exact Or.inr ⟨1,zero_lt_one,by simp [he]⟩
  · exact Or.inl (hpos w hw he)

theorem vertex_ray_segment {s : Set Space} (hs : s.Finite) {v u : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hu : u ∈ vertexLinkRays s v) :
    ∃ w ∈ polygonVertices (convexHull ℝ s), w ≠ v ∧
      segment ℝ v w ∈ polygonEdges (convexHull ℝ s) ∧ u = ‖w-v‖⁻¹ • (w-v) := by
  rw [vertexLinkRays_eq_edges hs hv] at hu
  obtain ⟨E,hE,w,hw,hne,he⟩ := hu
  obtain ⟨a,b,hab,hseg,hpts⟩ := affineDim_one_vertices hs hE.1
  have vmem : v ∈ ({a,b} : Set Space) := hpts ▸ ⟨hE.2,hv.isExtreme.mem_extremePoints⟩
  have wmem : w ∈ ({a,b} : Set Space) := hpts ▸ hw
  refine ⟨w,hw.2,hne,?_,he⟩
  have eq : segment ℝ v w = E := by
    rcases vmem with va | vb <;> rcases wmem with wa | wb
    · exact (hne (wa.trans va.symm)).elim
    · simpa only [va,(mem_singleton_iff.mp wb)] using hseg.symm
    · simpa only [(mem_singleton_iff.mp vb),wa,segment_symm (𝕜 := ℝ) b a] using hseg.symm
    · exact (hne ((mem_singleton_iff.mp wb).trans (mem_singleton_iff.mp vb).symm)).elim
  exact eq.symm ▸ hE.1

theorem short_maximum_edge_base {s : Set Space} [Finite s] {v u d : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hmax : shortMaximum (vertexLinkRays s v) d u) :
    ∃ H : ProperFace s, v ∈ H.carrier ∧ faceDim H = 1 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, v+t • d ∈ interior (convexHull ℝ s) →
        activeFace (v+t • d) H ∧ faceFoot H (v+t • d) = v + (t * ⟪d,u⟫) • u := by
  obtain ⟨w,hw,hwv,hE,dir⟩ := vertex_ray_segment s.toFinite hv hmax.1
  let E := segment ℝ v w
  have hproper : E ≠ convexHull ℝ s := fun eq ↦ by
    have hh := hE.2
    change affineDim E = 1 at hh
    rw [eq,affineDim_full hn] at hh
    contradiction
  let H : ProperFace s := ⟨E,hE.1,⟨v,left_mem_segment ℝ v w⟩,hproper⟩
  refine ⟨H,left_mem_segment ℝ v w,hE.2,?_⟩
  obtain ⟨_,hunit,_,_,hcone,_⟩ := vertexLinkRays_spec s.toFinite hv hn
  have hu := hunit u hmax.1
  let k := d - ⟪d,u⟫ • u
  let f := innerSL ℝ k
  have eval (x : Space) : f x = ⟪d,cornerTangent u x⟫ := by
    change ⟪d-⟪d,u⟫ • u,x⟫ = ⟪d,x - ⟪u,x⟫ • u⟫
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,mul_comm]
  have fu : f u = 0 := by simp [eval,cornerTangent,hu]
  have len := norm_pos_iff.mpr (sub_ne_zero.mpr hwv)
  have wv : w-v = ‖w-v‖ • u := by rw [dir,smul_smul,mul_inv_cancel₀ len.ne',one_smul]
  have on (x : Space) (hx : x ∈ E) : f (x-v) = 0 := by
    obtain ⟨a,_,he⟩ := (segment_eq_image' ℝ v w ▸ hx : x ∈ (fun t : ℝ ↦ v+t • (w-v)) '' Icc 0 1)
    rw [← he,add_sub_cancel_left,wv,map_smul,map_smul,fu,smul_zero,smul_zero]
  have off (x : Space) (hx : x ∈ s) (hxe : x ∉ E) : 0 < f (x-v) := by
    have hne : x ≠ v := fun eq ↦ hxe (eq ▸ left_mem_segment ℝ v w)
    have hC : x-v ∈ ConvexCone.hull ℝ (vertexLinkRays s v) := by
      rw [hcone]
      exact ConvexCone.subset_hull ⟨x,⟨hx,hne⟩,rfl⟩
    rcases cone_strict_except_ray fu (fun z hz h ↦ (eval z).symm ▸ hmax.2.2 z hz h) hC with h | ⟨r,_,he⟩
    · exact h
    · obtain ⟨g,hg⟩ := hE.1 ⟨v,left_mem_segment ℝ v w⟩
      change E = g.toExposed (convexHull ℝ s) at hg
      have vv : v ∈ E := left_mem_segment ℝ v w
      have ww : w ∈ E := right_mem_segment ℝ v w
      rw [hg] at vv ww
      have gwe := le_antisymm (vv.2 w ww.1) (ww.2 v vv.1)
      have gu : g u = 0 := by simp [dir,map_sub,gwe]
      have gx := congrArg g he
      simp only [map_sub,map_smul,gu,smul_zero,sub_eq_zero] at gx
      exact (hxe (hg.symm ▸ ⟨subset_convexHull ℝ s hx,fun a ha ↦ gx.symm ▸ vv.2 a ha⟩)).elim
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ‖w-v‖ / ⟪d,u⟫ :=
    (gt_mem_nhds (div_pos len hmax.2.1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t hlt ht hi
  let y := v+t • d
  let q := v+(t*⟪d,u⟫) • u
  have tq : 0 < t*⟪d,u⟫ := mul_pos ht hmax.2.1
  have hq : q ∈ openSegment ℝ v w := by
    rw [openSegment_eq_image']
    exact ⟨(t*⟪d,u⟫)/‖w-v‖,⟨div_pos tq len,(div_lt_one len).mpr ((lt_div_iff₀ hmax.2.1).mp hlt)⟩,
      by change v + ((t*⟪d,u⟫)/‖w-v‖) • (w-v) = _; simp [q,dir,smul_smul,div_eq_mul_inv]⟩
  have hqE : q ∈ E := openSegment_subset_segment ℝ v w hq
  have hl := leastFace_open_edge s.toFinite hE.1 hq
  have yq : y-q = t • k := by dsimp [y,q,k]; module
  have eq (x : Space) : ⟪y-q,x-q⟫ = t * f (x-v) := by
    rw [yq,real_inner_smul_left]
    change t * f (x-q) = _
    rw [show x-q = (x-v) - (q-v) by abel,map_sub,on q hqE,sub_zero]
  have hst : strictNormal (convexHull ℝ s) y q := by
    apply strictNormal_of_strictOutside (hE.1.subset hqE)
      (fun he ↦ proper_face_excludes_interior hE.1 hproper hqE (he ▸ hi))
    · intro x hx
      rw [hl] at hx
      rw [eq,on x hx,mul_zero]
    · intro x hx hxe
      change ⟪y-q,q⟫ < ⟪y-q,x⟫
      rw [← sub_pos,← inner_sub_right,eq]
      exact mul_pos ht (off x hx fun h ↦ hxe (hl.symm ▸ h))
  have hf : faceFoot H y = q := (strict_receives_iff hst (faceData H) H.exposed).mpr hl.symm
  exact ⟨by change strictNormal _ y (faceFoot H y) ∧ _; rw [hf]; exact ⟨hst,hl.symm⟩,hf⟩

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped RealInnerProductSpace Topology Classical

theorem strict_vertex_of_products {s : Set Space} {v y : Space} (hv : v ∈ convexHull ℝ s)
    (hy : v ≠ y) (hp : ∀ a ∈ s, a ≠ v → 0 < ⟪y-v,a-v⟫) :
    strictNormal (convexHull ℝ s) y v ∧ leastFace (convexHull ℝ s) v = {v} := by
  let f := innerSL ℝ (v-y)
  let P := convexHull ℝ s
  have hn (a) (ha : a ∈ s) (h : a ≠ v) : f a < f v := by
    change ⟪v-y,a⟫ < ⟪v-y,v⟫
    rw [← sub_neg, ← inner_sub_right, ← neg_sub y v, inner_neg_left, neg_lt_zero]
    exact hp a ha h
  have hall : P ⊆ {a | f a ≤ f v} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    intro a ha
    by_cases h : a = v
    · simp [h]
    · exact (hn a ha h).le
  have hvF : v ∈ f.toExposed P := ⟨hv,fun _ ha ↦ hall ha⟩
  have eq : f.toExposed P = {v} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hvF)
    rw [exposed_eq_generated (ContinuousLinearMap.toExposed.isExposed (l := f) (A := P))]
    apply convexHull_min _ (convex_singleton _)
    intro a ha
    by_contra he
    exact (hn a ha.1 he).not_ge (ha.2.2 v hv)
  have he : IsExposed ℝ P {v} := eq ▸ ContinuousLinearMap.toExposed.isExposed
  have hl := Subset.antisymm (leastFace_subset he (mem_singleton v))
    (singleton_subset_iff.mpr (mem_leastFace P v))
  exact ⟨⟨⟨hv,hy,fun x hx ↦ by rw [inner_sub_right,sub_nonpos]; exact hall hx⟩,hl.trans eq.symm⟩,hl⟩

theorem strict_vertex_iff_products {s : Set Space} {v y : Space} (hv : v ∈ convexHull ℝ s)
    (hy : v ≠ y) :
    (strictNormal (convexHull ℝ s) y v ∧ leastFace (convexHull ℝ s) v = {v}) ↔
      ∀ a ∈ s, a ≠ v → 0 < ⟪y-v,a-v⟫ := by
  refine ⟨?_,fun h ↦ strict_vertex_of_products hv hy h⟩
  rintro ⟨h,he⟩ a ha hne
  have haP := subset_convexHull ℝ s ha
  have hh := h.1.2.2 _ haP
  have hs : ⟪v-y,a-v⟫ < 0 := lt_of_le_of_ne hh (fun eq ↦ by
    have le : ⟪v-y,v⟫ ≤ ⟪v-y,a⟫ := by rw [inner_sub_right,sub_eq_zero] at eq; exact eq.ge
    have hm : a ∈ (innerSL ℝ (v-y)).toExposed (convexHull ℝ s) := ⟨haP,fun x hx ↦ by
      have hh := h.1.2.2 _ hx
      rw [inner_sub_right,sub_nonpos] at hh
      exact hh.trans le⟩
    rw [← h.2,he] at hm
    exact hne hm)
  rwa [← neg_sub y v,inner_neg_left,neg_lt_zero] at hs

theorem farthest_vertex_near {s : Set Space} (hs : s.Finite) {y v : Space}
    (hv : v ∈ convexHull ℝ s) (hy : v ≠ y) (hm : ∀ x ∈ s, ‖x-y‖ ≤ ‖v-y‖) :
    ∀ᶠ z in 𝓝 y, strictNormal (convexHull ℝ s) z v ∧ leastFace (convexHull ℝ s) v = {v} := by
  have h : ∀ᶠ z in 𝓝 y, ∀ x ∈ s, x ≠ v → 0 < ⟪z-v,x-v⟫ := by
    rw [hs.eventually_all]
    intro x hx
    by_cases he : x = v
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    have hp := farthest_strict he (hm x hx)
    rw [← neg_sub y v,inner_neg_left,neg_lt_zero] at hp
    have hc : Continuous (fun z : Space ↦ ⟪z-v,x-v⟫) := by fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt hp).mono fun _ hz _ ↦ hz
  filter_upwards [h, eventually_ne_nhds hy.symm] with z hz hne
  exact strict_vertex_of_products hv hne.symm hz

theorem two_strict_by_dimension {s : Set Space} [Finite s] {y a b : Space} {k : ℕ}
    (hy : y ∈ convexHull ℝ s) (hab : a ≠ b)
    (ha : strictNormal (convexHull ℝ s) y a) (hb : strictNormal (convexHull ℝ s) y b)
    (da : affineDim (leastFace (convexHull ℝ s) a) = k)
    (db : affineDim (leastFace (convexHull ℝ s) b) = k) : 2 ≤ strictFaceCount (s := s) y k := by
  have one (p : Space) (hp : strictNormal (convexHull ℝ s) y p)
      (hd : affineDim (leastFace (convexHull ℝ s) p) = k) :
      ∃ H : ProperFace s, activeFace y H ∧ faceDim H = k ∧ faceFoot H y = p := by
    let H := (strictBasesEquiv hy).symm ⟨p,hp⟩
    have hfoot : faceFoot H.val y = p :=
      congrArg Subtype.val ((strictBasesEquiv hy).apply_symm_apply ⟨p,hp⟩)
    exact ⟨H.val,H.property,(congrArg affineDim H.property.2).trans (hfoot ▸ hd),hfoot⟩
  obtain ⟨F,hF,dF,eF⟩ := one _ ha da
  obtain ⟨G,hG,dG,eG⟩ := one _ hb db
  apply Finset.one_lt_card.mpr
  exact ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF,dF⟩,G,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG,dG⟩,fun eq ↦ hab (eF.symm.trans (eq ▸ eG))⟩

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology Pointwise

theorem short_maximum_smul_iff {G : Set Space} {u d : Space} {t : ℝ} (ht : 0 < t) :
    shortMaximum G (t • d) u ↔ shortMaximum G d u := by
  simp [shortMaximum,real_inner_smul_left,ht]

theorem short_maximum_open {G : Set Space} (hG : G.Finite) (u : Space) :
    IsOpen {d | shortMaximum G d u} := by
  apply isOpen_iff_mem_nhds.mpr
  intro d hd
  change shortMaximum G d u at hd
  have he : ∀ᶠ z in 𝓝 d, ∀ w ∈ G, w ≠ u → 0 < ⟪z,cornerTangent u w⟫ := by
    rw [hG.eventually_all]
    intro w hw
    by_cases h : w = u
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    have hc : Continuous (fun z : Space ↦ ⟪z,cornerTangent u w⟫) := by fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt (hd.2.2 w hw h)).mono fun _ hz _ ↦ hz
  have hc : Continuous (fun z : Space ↦ ⟪z,u⟫) := by fun_prop
  filter_upwards [he,continuousAt_const.eventually_lt hc.continuousAt hd.2.1] with z hz hp
  exact ⟨hd.1,hp,hz⟩

/-- An open set of cone directions meets the actual interior of the polytope.
The displacement can also avoid the line joining the source to a specified vertex. -/
theorem admissible_interior_ray {s : Set Space} {v d w : Space}
    (hn : (interior (convexHull ℝ s)).Nonempty) (hd : d ∈ ConvexCone.hull ℝ (outgoingVectors s v))
    {U : Set Space} (ho : IsOpen U) (hu : d ∈ U) (hsc : ∀ a : ℝ, 0 < a → ∀ x, a • x ∈ U ↔ x ∈ U) :
    ∃ x ∈ U, v+x ∈ interior (convexHull ℝ s) ∧ x ∉ Submodule.span ℝ {w-v} := by
  let P := convexHull ℝ s
  let T := (Homeomorph.addLeft v) ⁻¹' P
  have hc : Convex ℝ T := by
    change Convex ℝ ((fun x ↦ v+x) ⁻¹' P)
    simpa only [add_comm v] using (convex_convexHull ℝ s).translate_preimage_right v
  have gen : outgoingVectors s v ⊆ T := by
    rintro _ ⟨a,⟨ha,_⟩,rfl⟩
    change v + (a-v) ∈ P
    simpa using subset_convexHull ℝ s ha
  have hD := (ConvexCone.mem_hull_of_convex hc).mp ((ConvexCone.hull_min (C := ConvexCone.hull ℝ T) (gen.trans ConvexCone.subset_hull)) hd)
  obtain ⟨r,hr,x,hx,he⟩ := hD
  change r • x = d at he
  have hxu : x ∈ U := (hsc r hr x).mp (he.symm ▸ hu)
  have ht : (interior T).Nonempty := by
    rw [show interior T = (Homeomorph.addLeft v) ⁻¹' interior P from
      ((Homeomorph.addLeft v).preimage_interior P).symm]
    exact hn.preimage (Homeomorph.addLeft v).surjective
  have incl : x ∈ closure (interior T) := (hc.closure_interior_eq_closure_of_nonempty_interior ht).symm ▸ subset_closure hx
  obtain ⟨b,hb,hbU⟩ := ((mem_closure_iff_frequently.mp incl).and_eventually (ho.mem_nhds hxu)).exists
  let B := interior T ∩ U
  have openB : IsOpen B := isOpen_interior.inter ho
  let L : Submodule ℝ Space := Submodule.span ℝ {w-v}
  have hex : ∃ a ∈ B, a ∉ L := by
    by_contra! h
    have htop := L.eq_top_of_nonempty_interior'
      ((show B.Nonempty from ⟨b,hb,hbU⟩).mono (openB.interior_eq ▸ interior_mono h))
    have low : Module.finrank ℝ L ≤ 1 := by
      by_cases h : w-v = 0
      · change Module.finrank ℝ (Submodule.span ℝ ({w-v} : Set Space)) ≤ 1
        rw [h,Submodule.span_zero_singleton]
        simp
      · exact (finrank_span_singleton h).le
    rw [htop,finrank_top,finrank_euclideanSpace_fin] at low
    omega
  obtain ⟨a,⟨ha,haU⟩,hne⟩ := hex
  refine ⟨a,haU,?_,hne⟩
  change a ∈ (Homeomorph.addLeft v) ⁻¹' interior P
  rwa [(Homeomorph.addLeft v).preimage_interior]

theorem ray_exit {s : Set Space} (hs : s.Finite) {v d : Space} (hv : v ∈ convexHull ℝ s)
    (hd : d ≠ 0) (hi : v+d ∈ interior (convexHull ℝ s)) :
    ∃ T : ℝ, 1 < T ∧ v+T • d ∈ convexHull ℝ s ∧ v+T • d ∉ interior (convexHull ℝ s) ∧
      ∀ t ∈ Ioo 0 T, v+t • d ∈ interior (convexHull ℝ s) := by
  let P := convexHull ℝ s
  let f (t : ℝ) := v+t • d
  have emb : Topology.IsClosedEmbedding f :=
    (Homeomorph.addLeft v).isClosedEmbedding.comp (isClosedEmbedding_smul_left hd)
  have hc := emb.continuous
  have h1 : f 1 ∈ interior P := by simpa [f] using hi
  have more : ∃ t : ℝ, 1 < t ∧ f t ∈ interior P := by
    have he : ∀ᶠ t : ℝ in 𝓝 1, f t ∈ interior P := hc.continuousAt (isOpen_interior.mem_nhds h1)
    exact ((show ∀ᶠ t : ℝ in 𝓝[>] 1, t ∈ Ioi 1 from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t : ℝ in 𝓝[>] 1, t ∈ Ioi 1 ∧ f t ∈ interior P).exists
  obtain ⟨t,th,ti⟩ := more
  obtain ⟨T,ht,hmax⟩ := (emb.isCompact_preimage (hs.isCompact_convexHull ℝ)).exists_isMaxOn
    (show (f ⁻¹' P).Nonempty from ⟨t,show f t ∈ P from interior_subset ti⟩) continuous_id.continuousOn
  have htT : t ≤ T := hmax (show f t ∈ P from interior_subset ti)
  have hT := th.trans_le htT
  refine ⟨T,hT,ht,?_,?_⟩
  · intro hm
    have he : ∀ᶠ t : ℝ in 𝓝 T, f t ∈ interior P := hc.continuousAt (isOpen_interior.mem_nhds hm)
    obtain ⟨b,hb,hbP⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] T, b ∈ Ioi T from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ b : ℝ in 𝓝[>] T, b ∈ Ioi T ∧ f b ∈ interior P).exists
    exact (show T < b from hb).not_ge (show b ≤ T from hmax (show f b ∈ P from interior_subset hbP))
  · intro b h
    rcases lt_trichotomy b 1 with hlt | rfl | hgt
    · apply (convex_convexHull ℝ s).openSegment_self_interior_subset_interior hv hi
      rw [openSegment_eq_image']
      exact ⟨b,⟨h.1,hlt⟩,by simp⟩
    · simpa using hi
    · apply (convex_convexHull ℝ s).openSegment_interior_self_subset_interior hi ht
      rw [openSegment_eq_image']
      refine ⟨(b-1)/(T-1),⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith [h.2])⟩,?_⟩
      change v+d+((b-1)/(T-1)) • (v+T • d-(v+d)) = v+b • d
      rw [show v+T • d-(v+d) = (T-1) • d by rw [sub_smul,one_smul]; abel,
        smul_smul,div_mul_cancel₀ _ (by linarith)]
      module

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

theorem no_ten_bounds {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (hno : ¬ ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i)) :
    strictFaceCount (s := s) y 2 + strictFaceCount (s := s) y 1 + strictFaceCount (s := s) y 0 ≤ 8 ∧
    strictFaceCount (s := s) y 1 ≤ 3 ∧ strictFaceCount (s := s) y 2 + strictFaceCount (s := s) y 0 ≤ 5 := by
  have he : ¬ 4 ≤ strictFaceCount (s := s) y 1 :=
    fun h ↦ hno (strictNormal_iff_count_ge hy (Or.inr (Or.inl h)))
  obtain ⟨_,h₁,h₂⟩ := strict_count_relations hy
  omega

theorem faceFoot_vertex_iff (H : ProperFace s) (v : Space) :
    faceFoot H v = v ↔ v ∈ H.carrier := by
  constructor
  · intro h
    exact h ▸ (faceData H).foot_mem v
  · intro h
    exact (faceData H).foot_eq_iff.mpr ⟨h,by simp⟩

/-- The alternating mass of the proper faces containing an exposed vertex is one. -/
theorem incident_vertex_mass {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    (∑ H : ProperFace s with v ∈ H.carrier, faceWeight H) = 1 := by
  let f : StrongDual ℝ Space := 0
  let A := lowerFaces (convexHull ℝ s) {v} f (f v)
  have he (H : ProperFace s) : v ∈ H.carrier ↔ H.carrier ∈ A :=
    ⟨fun h ↦ ⟨H.exposed,H.proper,singleton_subset_iff.mpr h,fun _ _ ↦ le_rfl⟩,
      fun h ↦ h.2.2.1 rfl⟩
  simp_rw [he]
  rw [face_sum_mass A (fun F h ↦ ⟨h.1,⟨v,h.2.2.1 rfl⟩,h.2.1⟩)]
  have ht : vertexFaceTrace s v {v} ∅ := fun _ _ h ↦ iff_of_false h id
  have dimP := affineDim_full hn
  have dimQ := vertexSection_dim hv (by omega)
  have hdQ : affineDim (vertexSection s v) = 2 := by omega
  have hd := vertex_mass_descent s.toFinite hv hv (mem_singleton v) isExposed_empty ht f
  have hr : (sectionGenerators s v).Finite := (s.toFinite.sdiff (t := {v})).image _
  rw [vertexSection_eq] at hdQ hd
  rw [full_polygon_mass hr hdQ f 0 (fun _ _ ↦ le_rfl)] at hd
  exact hd.trans (by decide)

theorem eventually_incident_mass (v : Space) :
    ∀ᶠ y in 𝓝 v, y ∈ interior (convexHull ℝ s) →
      (∑ H : ProperFace s with v ∈ H.carrier, activeWeight y H) =
      ∑ H : ProperFace s with v ∈ H.carrier, faceWeight H := by
  filter_upwards [nearby_fibers_refine (fun H : ProperFace s ↦ faceFoot H) faceFoot_continuous v]
    with y href hy
  let A := Finset.univ.filter (fun H : ProperFace s ↦ v ∈ H.carrier)
  let g (H : ProperFace s) := faceFoot H y
  let B := A.image g
  have heq : Finset.univ.filter (fun i ↦ g i ∈ B) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A, Finset.mem_image]
    exact ⟨fun ⟨j,hj,h⟩ ↦ (faceFoot_vertex_iff i v).mp
      ((href _ _ h).symm.trans ((faceFoot_vertex_iff j v).mpr hj)),fun hi ↦ ⟨_,hi,rfl⟩⟩
  have sums (f : ProperFace s → ℤ) :
      (∑ z ∈ B, ∑ i with g i = z, f i) = ∑ i ∈ A, f i := by
    rw [Finset.sum_fiberwise_eq_sum_filter, heq]
  calc
    _ = ∑ z ∈ B, ∑ i with g i = z, activeWeight y i := (sums _).symm
    _ = ∑ z ∈ B, ∑ i with g i = z, faceWeight i :=
      Finset.sum_congr rfl fun z _ ↦ pointwise_token_identity hy z
    _ = _ := sums _

/-- Near a vertex, the strict branches on incident faces still have total signed mass one.
The pointwise token formula is used only at interior centers. -/
theorem eventually_incident_active_mass {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∀ᶠ y in 𝓝 v, y ∈ interior (convexHull ℝ s) →
      (∑ H : ProperFace s with v ∈ H.carrier, activeWeight y H) = 1 := by
  filter_upwards [eventually_incident_mass (s := s) v] with y hy hi
  exact (hy hi).trans (incident_vertex_mass hv hn)

noncomputable def incidentStrictFaces (s : Set Space) [Finite s] (v y : Space) :=
  Finset.univ.filter (fun H : ProperFace s ↦ v ∈ H.carrier ∧ activeFace y H)

/-- Each strict incident edge requires one more positive branch; there is also a net
positive branch from the vertex mass. Three such edges therefore force seven branches. -/
theorem eventually_incident_count {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∀ᶠ y in 𝓝 v, y ∈ interior (convexHull ℝ s) →
      (incidentStrictFaces s v y).card =
      1 + 2 * ((incidentStrictFaces s v y).filter (fun H ↦ faceDim H = 1)).card := by
  filter_upwards [eventually_incident_active_mass hv hn] with y hm hy
  have hm := hm hy
  have h : ((incidentStrictFaces s v y).card : ℤ) -
      2 * (((incidentStrictFaces s v y).filter (fun H ↦ faceDim H = 1)).card : ℤ) = 1 := by
    rw [← hm]
    simp only [incidentStrictFaces, Finset.filter_filter, ← Finset.sum_boole,
      Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro H _
    rcases faceDim_cases H with h | h | h <;> by_cases hi : v ∈ H.carrier <;>
      by_cases ha : activeFace y H <;> simp [h,hi,ha,activeWeight,faceWeight]
  omega

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

omit [Finite s] in

theorem boundary_face_proper {v : Space} (hv : v ∈ convexHull ℝ s) (hb : v ∉ interior (convexHull ℝ s))
    (hn : (interior (convexHull ℝ s)).Nonempty) : leastFace (convexHull ℝ s) v ≠ convexHull ℝ s := by
  obtain ⟨f,hf,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ s) hb hn
  have hm : v ∈ f.toExposed (convexHull ℝ s) := ⟨hv,hs⟩
  have sub := leastFace_subset ContinuousLinearMap.toExposed.isExposed hm
  intro he
  rw [he] at sub
  obtain ⟨a,ha⟩ := hn
  have hmax : IsMaxOn f (convexHull ℝ s) a := (sub (interior_subset ha)).2
  exact hf ((hmax.isLocalMax (mem_interior_iff_mem_nhds.mp ha)).hasFDerivAt_eq_zero f.hasFDerivAt)

theorem boundary_incident_mass {v : Space} (hv : v ∈ convexHull ℝ s) (hb : v ∉ interior (convexHull ℝ s))
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    (∑ H : ProperFace s with v ∈ H.carrier, faceWeight H) = 1 := by
  let P := convexHull ℝ s
  let D := leastFace P v
  have hd := leastFace_exposed s.toFinite hv
  have hm : v ∈ D := mem_leastFace _ _
  have hprop := boundary_face_proper hv hb hn
  let H : ProperFace s := ⟨D,hd,⟨v,hm⟩,hprop⟩
  have rank := affineDim_full hn
  let A := {F | IsExposed ℝ P F ∧ F ≠ P ∧ v ∈ F}
  have eq (F : ProperFace s) : v ∈ F.carrier ↔ F.carrier ∈ A :=
    ⟨fun h ↦ ⟨F.exposed,F.proper,h⟩,fun h ↦ h.2.2⟩
  have incl (F : Set Space) (hF : F ∈ A) : D ⊆ F := leastFace_subset hF.1 hF.2.2
  have greater (F : Set Space) (hF : F ∈ A) (hn : F ≠ D) : affineDim D < affineDim F :=
    exposed_affineDim_lt (hd.mono hF.1.subset (incl _ hF)) ⟨v,hm⟩ hn.symm
  have rankF (F : Set Space) (hF : F ∈ A) : affineDim F < 3 := by
    exact (exposed_affineDim_lt hF.1 ⟨v,hF.2.2⟩ hF.2.1).trans_le rank.le
  have mass (k : ℕ) (h : affineDim D = k) :
      familyMass {D} = (-1 : ℤ)^k := by
    rw [familyMass_const (finite_singleton D) (k := (-1 : ℤ)^k),ncard_singleton]
    · simp
    · rintro F rfl
      simp [augmentedWeight,show D.Nonempty from ⟨_,hm⟩,h]
  rcases faceDim_cases H with h0 | h1 | h2
  · have hs := (affineDim_eq_zero_iff.mp h0).eq_singleton_of_mem hm
    exact incident_vertex_mass (hs ▸ hd) hn
  all_goals
    refine Eq.trans ?_ ((face_sum_mass (s := s) A (fun F h ↦ ⟨h.1,⟨v,h.2.2⟩,h.2.1⟩)).trans ?_)
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext H
    simp only [Finset.mem_filter,eq H]
  · change affineDim D = 1 at h1
    let B := facetsOver P D
    have eqA : A = {D} ∪ B := by
      ext F
      constructor
      · intro hF
        by_cases e : F = D
        · exact Or.inl e
        · have hh := greater F hF e
          have hr := rankF F hF
          exact Or.inr ⟨hF.1,by omega,incl F hF⟩
      · rintro (e | ⟨hF,h2,sub⟩)
        · exact (mem_singleton_iff.mp e) ▸ And.intro hd ⟨hprop,hm⟩
        · exact ⟨hF,fun e ↦ by rw [e,rank] at h2; contradiction,sub hm⟩
    have fin : B.Finite := (finite_exposed s.toFinite).subset fun _ h ↦ h.1
    have dis : Disjoint {D} B := Set.disjoint_singleton_left.mpr fun h ↦ by
      have hh : affineDim D = 2 := h.2.1
      omega
    rw [eqA,familyMass_union (finite_singleton D) fin dis,mass 1 h1,familyMass_const fin (k := 1)]
    · rw [show B.ncard = 2 from edge_two_facets s.toFinite rank ⟨hd,h1⟩]
      decide
    · intro F hF
      simp [augmentedWeight,show F.Nonempty from ⟨v,hF.2.2 hm⟩,hF.2.1]
  · change affineDim D = 2 at h2
    have eqA : A = {D} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (show D ∈ A from ⟨hd,hprop,hm⟩))
      intro F hF
      by_contra e
      have h := greater F hF e
      have hr := rankF F hF
      omega
    rw [eqA,mass 2 h2]
    decide

theorem boundary_near_strict_face {v : Space} (hv : v ∈ convexHull ℝ s) (hb : v ∉ interior (convexHull ℝ s))
    (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∀ᶠ y in 𝓝 v, y ∈ interior (convexHull ℝ s) → ∃ H : ProperFace s, v ∈ H.carrier ∧ activeFace y H := by
  filter_upwards [eventually_incident_mass (s := s) v] with y he hy
  have h := (he hy).trans (boundary_incident_mass hv hb hn)
  by_contra! hnone
  have hz : (∑ H : ProperFace s with v ∈ H.carrier, activeWeight y H) = 0 :=
    Finset.sum_eq_zero fun H hh ↦ if_neg (hnone H (Finset.mem_filter.mp hh).2)
  omega

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

omit [Finite s] in
private theorem faceWeight_ne_zero (H : ProperFace s) : faceWeight H ≠ 0 :=
  pow_ne_zero _ (by decide)

theorem activeWeight_ne_zero {y : Space} {H : ProperFace s} :
    activeWeight y H ≠ 0 ↔ activeFace y H := by
  by_cases h : activeFace y H <;> simp [activeWeight,h,faceWeight_ne_zero]

theorem same_foot_of_active {F H : ProperFace s} {y : Space}
    (hF : activeFace y F) (h : faceFoot H y = faceFoot F y) : H = F :=
  ProperFace.ext_carrier (((strict_receives_iff hF.1 (faceData H) H.exposed).mp h).trans hF.2.symm)

theorem path_fiber_mass {X : Type*} [TopologicalSpace X] {y : X → Space}
    (hc : Continuous y) (hi : ∀ t, y t ∈ interior (convexHull ℝ s)) (t : X) (z : Space) :
    ∀ᶠ u in 𝓝 t, (∑ H : ProperFace s with faceFoot H (y t) = z, activeWeight (y u) H) =
      ∑ H : ProperFace s with faceFoot H (y t) = z, activeWeight (y t) H :=
  limiting_fiber_mass (fun H u ↦ faceFoot H (y u)) (fun H ↦ (faceFoot_continuous H).comp hc)
    faceWeight (fun u ↦ activeWeight (y u)) (fun u ↦ pointwise_token_identity (hi u)) t z

/-- A strict branch persists under small changes of an interior center. -/
theorem activeFace_open_on_path {X : Type*} [TopologicalSpace X] {y : X → Space}
    (hc : Continuous y) (hi : ∀ t, y t ∈ interior (convexHull ℝ s)) (F : ProperFace s) :
    IsOpen {t | activeFace (y t) F} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change activeFace (y t) F at ht
  have heq : Finset.univ.filter (fun H : ProperFace s ↦ faceFoot H (y t) = faceFoot F (y t)) = {F} := by
    ext H
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using
      (show faceFoot H (y t) = faceFoot F (y t) ↔ H = F from
        ⟨same_foot_of_active ht, fun h ↦ h ▸ rfl⟩)
  filter_upwards [path_fiber_mass hc hi t (faceFoot F (y t))] with x hx
  rw [heq,Finset.sum_singleton,Finset.sum_singleton] at hx
  exact activeWeight_ne_zero.mp (hx ▸ activeWeight_ne_zero.mpr ht)

noncomputable def activeFacesAt (s : Set Space) [Finite s] (y : Space) :=
  Finset.univ.filter (fun H : ProperFace s ↦ activeFace y H)

theorem mem_activeFacesAt {y : Space} {F : ProperFace s} :
    F ∈ activeFacesAt s y ↔ activeFace y F := by simp [activeFacesAt]

/-- At the limit of centers with a fixed set of strict faces, losing any one of
them forces two approaching faces of opposite weight to have the same limiting foot. -/
theorem opposite_collision_at_limit {X : Type*} [TopologicalSpace X] {y : X → Space}
    (hc : Continuous y) (hi : ∀ t, y t ∈ interior (convexHull ℝ s)) {A : Finset (ProperFace s)}
    {t : X} (ht : t ∈ closure {u | activeFacesAt s (y u) = A})
    {F : ProperFace s} (hf : F ∈ A) (hloss : ¬ activeFace (y t) F) :
    ∃ G ∈ A, faceFoot G (y t) = faceFoot F (y t) ∧ faceWeight G * faceWeight F < 0 := by
  let z := faceFoot F (y t)
  have hz : ∀ H : ProperFace s, faceFoot H (y t) = z → activeWeight (y t) H = 0 := by
    intro H h
    apply not_ne_iff.mp
    intro hw
    have ha := activeWeight_ne_zero.mp hw
    exact hloss ((same_foot_of_active ha h.symm).symm ▸ ha)
  have h := first_loss_has_opposite_signs (fun H u ↦ faceFoot H (y u))
    (fun H ↦ (faceFoot_continuous H).comp hc) faceWeight (fun u ↦ activeWeight (y u))
    (fun u ↦ pointwise_token_identity (hi u)) t z hz
  have hfq := mem_closure_iff_frequently.mp ht
  obtain ⟨x,hx,he⟩ := (hfq.and_eventually h).exists
  have hA : ∀ H : ProperFace s, activeFace (y x) H ↔ H ∈ A := fun H ↦ by
    rw [← show activeFacesAt s (y x) = A from hx,mem_activeFacesAt]
  have hwF : activeWeight (y x) F = faceWeight F := if_pos ((hA F).mpr hf)
  rcases lt_or_gt_of_ne (faceWeight_ne_zero F) with hn | hp
  · obtain ⟨G,hG,hp⟩ := he.mpr ⟨F,rfl,hwF.symm ▸ hn⟩
    have ha := activeWeight_ne_zero.mp hp.ne'
    refine ⟨G,(hA G).mp ha,hG,mul_neg_of_pos_of_neg ?_ hn⟩
    simpa [activeWeight,ha] using hp
  · obtain ⟨G,hG,hn⟩ := he.mp ⟨F,rfl,hwF.symm ▸ hp⟩
    have ha := activeWeight_ne_zero.mp hn.ne
    refine ⟨G,(hA G).mp ha,hG,mul_neg_of_neg_of_pos ?_ hp⟩
    simpa [activeWeight,ha] using hn

/-- On a connected path with a saturated initial count, only a physical collision
of opposite-sign branches can change the set of strict faces. -/
theorem continue_faces_on_path {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {y : X → Space} (hc : Continuous y) (hi : ∀ t, y t ∈ interior (convexHull ℝ s))
    (A : Finset (ProperFace s)) (hcard : ∀ t, (activeFacesAt s (y t)).card ≤ A.card)
    (hstart : ∃ t, activeFacesAt s (y t) = A)
    (hnoc : ∀ t ∈ closure {u | activeFacesAt s (y u) = A}, ∀ F ∈ A, ∀ G ∈ A,
      faceFoot G (y t) = faceFoot F (y t) → 0 ≤ faceWeight G * faceWeight F) :
    ∀ t, activeFacesAt s (y t) = A := by
  let U := {t | activeFacesAt s (y t) = A}
  have eq_of_mem (t : X) (hall : ∀ F ∈ A, activeFace (y t) F) : t ∈ U :=
    (Finset.eq_of_subset_of_card_le (fun F hF ↦ mem_activeFacesAt.mpr (hall F hF)) (hcard t)).symm
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have h : ∀ᶠ x in 𝓝 t, ∀ F ∈ A, activeFace (y x) F := by
      change ∀ᶠ x in 𝓝 t, ∀ F ∈ (A : Set (ProperFace s)), activeFace (y x) F
      rw [A.finite_toSet.eventually_all]
      intro F hF
      exact (activeFace_open_on_path hc hi F).mem_nhds
        (mem_activeFacesAt.mp ((show activeFacesAt s (y t) = A from ht).symm ▸ hF))
    exact h.mono eq_of_mem
  have hcl : IsClosed U := by
    apply closure_subset_iff_isClosed.mp
    intro t ht
    apply eq_of_mem
    intro F hF
    by_contra hl
    obtain ⟨G,hG,he,hm⟩ := opposite_collision_at_limit hc hi ht hF hl
    exact hm.not_ge (hnoc t ht F hF G hG he)
  have hU := IsClopen.eq_univ ⟨hcl,ho⟩ (show U.Nonempty from hstart)
  exact fun t ↦ show t ∈ U from hU ▸ mem_univ t

/-- Along a ray from a point of the face, two active projections are related by
the same dilation as the two centers. -/
theorem incident_foot_dilation {F : ProperFace s} {v y z : Space} {r : ℝ}
    (hv : v ∈ F.carrier) (hy : activeFace y F) (hz : activeFace z F)
    (hr : z-v = r • (y-v)) : faceFoot F z - v = r • (faceFoot F y - v) := by
  let a := faceFoot F y
  let b := faceFoot F z
  have ha : a ∈ F.carrier := (faceData F).foot_mem _
  have hb : b ∈ F.carrier := (faceData F).foot_mem _
  have ortho (i : Space) (hi : activeFace i F) (x : Space) (hx : x ∈ F.carrier) :
      ⟪i-faceFoot F i,x-v⟫ = 0 := by
    have h := token_orthogonal s.toFinite (faceData F) F.exposed i
    have hx' := h x (hi.2 ▸ hx)
    have hv' := h v (hi.2 ▸ hv)
    change ⟪i-faceFoot F i,x-faceFoot F i⟫ = 0 at hx'
    change ⟪i-faceFoot F i,v-faceFoot F i⟫ = 0 at hv'
    rw [show x-v = (x-faceFoot F i) - (v-faceFoot F i) by abel,
      inner_sub_right,hx',hv',sub_zero]
  let d := (b-v) - r • (a-v)
  have orth (i : Space) (hi : activeFace i F) : ⟪i-faceFoot F i,d⟫ = 0 := by
    simp only [d,inner_sub_right,real_inner_smul_right,ortho i hi b hb,ortho i hi a ha,mul_zero,sub_zero]
  have hid : d = r • (y-a) - (z-b) := by
    rw [show z = r • (y-v) + v from sub_eq_iff_eq_add.mp hr]
    dsimp [d]
    module
  have hh : ⟪d,d⟫ = 0 := by
    conv_lhs => lhs; rw [hid]
    rw [inner_sub_left,real_inner_smul_left,show ⟪y-a,d⟫ = 0 from orth y hy,
      show ⟪z-b,d⟫ = 0 from orth z hz,mul_zero,sub_zero]
  exact sub_eq_zero.mp (by simpa using hh)

theorem incident_foot_dist_le (F : ProperFace s) {v : Space} (hv : v ∈ F.carrier) (y : Space) :
    dist (faceFoot F y) v ≤ dist y v := by
  have h := (faceData F).foot_lipschitz.dist_le_mul y v
  change dist (faceFoot F y) (faceFoot F v) ≤ _ at h
  simpa [(faceFoot_vertex_iff F v).mpr hv] using h

/-- All initially active faces persist when they contain the source of the ray,
apart from one farthest vertex lying strictly beyond the distance travelled. -/
theorem continue_incident_and_farthest {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {v d w : Space} (r : X → ℝ) (hr : Continuous r) (hpos : ∀ t, 0 < r t)
    (hi : ∀ t, v + r t • d ∈ interior (convexHull ℝ s)) (A : Finset (ProperFace s))
    (hcard : ∀ t, (activeFacesAt s (v + r t • d)).card ≤ A.card)
    (start : X) (hstart : activeFacesAt s (v + r start • d) = A)
    (htype : ∀ F ∈ A, v ∈ F.carrier ∨ F.carrier = {w})
    (hfar : ∀ t, dist (v + r t • d) v < dist w v) :
    ∀ t, activeFacesAt s (v + r t • d) = A := by
  let y (t : X) := v + r t • d
  have hc : Continuous y := continuous_const.add (hr.smul continuous_const)
  let U := {t | activeFacesAt s (y t) = A}
  have active {F : ProperFace s} (hF : F ∈ A) {t : X} (ht : t ∈ U) :
      activeFace (y t) F := mem_activeFacesAt.mp ((show activeFacesAt s (y t) = A from ht).symm ▸ hF)
  have scale {F : ProperFace s} (hF : F ∈ A) (hv : v ∈ F.carrier) {t : X} (ht : t ∈ closure U) :
      faceFoot F (y t) - v = (r t / r start) • (faceFoot F (y start) - v) := by
    have hc₁ : Continuous (fun t ↦ faceFoot F (y t) - v) := ((faceFoot_continuous F).comp hc).sub continuous_const
    have hc₂ : Continuous (fun t ↦ (r t / r start) • (faceFoot F (y start)-v)) :=
      (hr.div_const _).smul continuous_const
    apply closure_minimal (t := {t | faceFoot F (y t) - v = (r t / r start) • (faceFoot F (y start)-v)})
      _ (isClosed_eq hc₁ hc₂) ht
    intro x hx
    apply incident_foot_dilation hv (active hF hstart) (active hF hx)
    simp [y,smul_smul,(hpos start).ne']
  have singleton_foot {F : ProperFace s} (hF : F.carrier = {w}) (t : X) : faceFoot F (y t) = w :=
    mem_singleton_iff.mp (hF ▸ (show faceFoot F (y t) ∈ F.carrier from (faceData F).foot_mem _))
  apply continue_faces_on_path hc hi A hcard ⟨start,hstart⟩
  intro t ht F hf G hg he
  suffices hh : G = F by subst G; exact mul_self_nonneg _
  rcases htype F hf with vf | wf <;> rcases htype G hg with vg | wg
  · have eq := scale hg vg ht
    rw [he,scale hf vf ht] at eq
    exact faceFoot_injective_on_active (y start) (active hg hstart) (active hf hstart)
      (sub_left_inj.mp ((smul_right_injective _ (div_pos (hpos t) (hpos start)).ne') eq.symm))
  · have hd := incident_foot_dist_le F vf (y t)
    rw [← he,singleton_foot wg] at hd
    exact ((hfar t).not_ge hd).elim
  · have hd := incident_foot_dist_le G vg (y t)
    rw [he,singleton_foot wf] at hd
    exact ((hfar t).not_ge hd).elim
  · exact ProperFace.ext_carrier (wg.trans wf.symm)

end OMA.TenNormals

/-! ## Skewness of every vertex link under the no-ten assumption -/

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

private theorem same_positive_ray {a b : Space} {r t : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hr : 0 < r) (ht : 0 < t) (h : r • a = t • b) : a = b := by
  have eq := congrArg norm h
  simp [norm_smul,ha,hb,abs_of_pos hr,abs_of_pos ht] at eq
  exact smul_right_injective _ ht.ne' (eq ▸ h)

theorem short_maxima_incident_count {d v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty)
    (U : Finset Space) (hU : ∀ u ∈ U, shortMaximum (vertexLinkRays s v) d u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, v+t • d ∈ interior (convexHull ℝ s) →
      U.card ≤ ((incidentStrictFaces s v (v+t • d)).filter (fun H ↦ faceDim H = 1)).card := by
  let spec (u : U) := short_maximum_edge_base hv hn (hU u u.property)
  let F (u : U) := (spec u).choose
  have facts (u : U) := (spec u).choose_spec
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : U, v+t • d ∈ interior (convexHull ℝ s) →
      activeFace (v+t • d) (F u) ∧ faceFoot (F u) (v+t • d) = v + (t*⟪d,u.val⟫) • u.val := by
    rw [Filter.eventually_all]
    exact fun u ↦ (facts u).2.2
  filter_upwards [h,self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t h ht hi
  let B := (incidentStrictFaces s v (v+t • d)).filter (fun H ↦ faceDim H = 1)
  have fB (u : U) : F u ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(facts u).1,(h u hi).1⟩,(facts u).2.1⟩
  let g (u : U) : B := ⟨F u,fB u⟩
  have hinj : Function.Injective g := by
    intro u w he
    have eq := congrArg (fun H : B ↦ faceFoot H.val (v+t • d)) he
    change faceFoot (F u) _ = faceFoot (F w) _ at eq
    rw [(h u hi).2,(h w hi).2,add_right_inj] at eq
    have norm := (vertexLinkRays_spec s.toFinite hv hn).2.1
    exact Subtype.ext (same_positive_ray (norm _ (hU u u.property).1) (norm _ (hU w w.property).1)
      (mul_pos ht (hU u u.property).2.1) (mul_pos ht (hU w w.property).2.1) eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

theorem farthest_generator {v : Space} (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∃ w ∈ s, w ≠ v ∧ ∀ x ∈ convexHull ℝ s, dist x v ≤ dist w v := by
  have hne := convexHull_nonempty_iff.mp (hn.mono interior_subset)
  obtain ⟨w,hw,hmax⟩ := Set.exists_max_image s (fun a ↦ dist a v) s.toFinite hne
  have hsub : convexHull ℝ s ⊆ Metric.closedBall v (dist w v) := convexHull_min hmax (convex_closedBall _ _)
  refine ⟨w,hw,?_,hsub⟩
  intro eqw
  rw [eqw] at hsub
  have hh : convexHull ℝ s ⊆ {v} := by simpa using hsub
  have imp := hn.mono (interior_mono hh)
  simp at imp

private theorem ray_contradiction {v d w : Space} {T : ℝ} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hw : w ∈ s) (hwv : w ≠ v) (far : ∀ a ∈ convexHull ℝ s, dist a v ≤ dist w v)
    (dne : d ≠ 0) (endne : v + T • d ≠ w)
    (hT : 0 < T) (hend : v + T • d ∈ convexHull ℝ s) (hb : v + T • d ∉ interior (convexHull ℝ s))
    (hi : ∀ t ∈ Ioo 0 T, v+t • d ∈ interior (convexHull ℝ s))
    (U : Finset Space) (h3 : 3 ≤ U.card) (hU : ∀ u ∈ U, shortMaximum (vertexLinkRays s v) d u)
    (hno : ∀ y ∈ interior (convexHull ℝ s), ¬ ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i)) :
    False := by
  let f (t : ℝ) := v+t • d
  have c : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hz : f 0 = v := by simp [f]
  have pos0 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  have hi0 : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ interior (convexHull ℝ s) :=
    (pos0.and
      ((gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds)).mono (fun t h ↦ hi t h)
  have hn : (interior (convexHull ℝ s)).Nonempty := ⟨_,hi0.exists.choose_spec⟩
  have hwP := subset_convexHull ℝ s hw
  have hwst := farthest_vertex_near s.toFinite hwP hwv (fun x hx ↦ by
    simpa [dist_eq_norm] using far x (subset_convexHull ℝ s hx))
  have ws := hwst.self_of_nhds
  have wE := ws.2 ▸ leastFace_exposed s.toFinite hwP
  have wpr : ({w} : Set Space) ≠ convexHull ℝ s := by
    intro he
    have hdim := affineDim_full (s := s) hn
    rw [← he,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := w))] at hdim
    contradiction
  let W : ProperFace s := ⟨{w},wE,singleton_nonempty _,wpr⟩
  have wfoot (x : Space) : faceFoot W x = w := (faceData W).foot_mem x
  have wf : ∀ᶠ x in 𝓝 v, activeFace x W := hwst.mono fun x h ↦ by
    change strictNormal _ x (faceFoot W x) ∧ _; rw [wfoot]; exact ⟨h.1,h.2.symm⟩
  have tend : Tendsto f (𝓝[>] 0) (𝓝 v) := hz ▸ c.continuousAt.continuousWithinAt
  have ht := ((gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t < T)
  have evI : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior (convexHull ℝ s) →
      (incidentStrictFaces s v (f t)).card = 1+2*((incidentStrictFaces s v (f t)).filter (fun H ↦ faceDim H = 1)).card :=
    tend (eventually_incident_count hv hn)
  have evW : ∀ᶠ t : ℝ in 𝓝[>] 0, activeFace (f t) W := tend wf
  obtain ⟨t,hti,htT,hint,hed,hinc,hW⟩ := (pos0.and (ht.and (hi0.and
    ((short_maxima_incident_count hv hn U hU).and (evI.and evW))))).exists
  let I := incidentStrictFaces s v (f t)
  let A := activeFacesAt s (f t)
  have hI : 7 ≤ I.card := by
    have h1 := hinc hint
    have h2 := hed hint
    change I.card = 1+2*(I.filter (fun H ↦ faceDim H = 1)).card at h1
    change U.card ≤ (I.filter _).card at h2
    omega
  have card (u : ℝ) (hu : f u ∈ interior (convexHull ℝ s)) : (activeFacesAt s (f u)).card ≤ 8 :=
    (activeFace_card (s := s) (f u)) ▸ (no_ten_bounds hu (hno _ hu)).1
  have Wout : W ∉ I := fun h ↦ hwv ((Finset.mem_filter.mp h).2.1 : v = w).symm
  have sub : insert W I ⊆ A := Finset.insert_subset (mem_activeFacesAt.mpr hW)
    (fun H hH ↦ mem_activeFacesAt.mpr (Finset.mem_filter.mp hH).2.2)
  have hlo : 8 ≤ (insert W I).card := by rw [Finset.card_insert_of_notMem Wout]; omega
  have eq := Finset.eq_of_subset_of_card_le sub ((card t hint).trans hlo)
  have typ (H) (hH : H ∈ A) : v ∈ H.carrier ∨ H.carrier = {w} := by
    rw [← eq,Finset.mem_insert] at hH
    rcases hH with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (Finset.mem_filter.mp h).2.1
  let J := Ioo (0:ℝ) T
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have along := continue_incident_and_farthest (s := s) (v := v) (d := d) (w := w)
    (fun u : J ↦ u.val) continuous_subtype_val (fun u ↦ u.property.1) (fun u ↦ hi _ u.property) A
    (fun u ↦ (card _ (hi _ u.property)).trans (eq ▸ hlo)) (⟨t,hti,htT⟩ : J) rfl typ
    (fun u ↦ lt_of_lt_of_le (b := dist (f T) v) (by
      simp only [f,dist_eq_norm,add_sub_cancel_left,norm_smul, Real.norm_eq_abs,
        abs_of_pos u.property.1,abs_of_pos hT]
      exact mul_lt_mul_of_pos_right u.property.2 (norm_pos_iff.mpr dne)) (far _ hend))
  have near : ∀ᶠ b : ℝ in 𝓝 T, f b ∈ interior (convexHull ℝ s) →
      ∃ H : ProperFace s, f T ∈ H.carrier ∧ activeFace (f b) H :=
    c.continuousAt (boundary_near_strict_face hend hb hn)
  have pos := (lt_mem_nhds hT).filter_mono (nhdsWithin_le_nhds (s := Iio T))
  have before : ∀ᶠ b : ℝ in 𝓝[<] T, b ∈ Iio T := self_mem_nhdsWithin
  obtain ⟨b,hbT,hbp,he⟩ := (before.and (pos.and (near.filter_mono nhdsWithin_le_nhds))).exists
  have bj : b ∈ J := ⟨hbp,hbT⟩
  obtain ⟨F,hF,ha⟩ := he (hi b bj)
  have hm := mem_activeFacesAt.mpr ha
  have along' := along (⟨b,bj⟩ : J)
  change activeFacesAt s (f b) = A at along'
  rw [along'] at hm
  rcases typ F hm with hvi | hw'
  · have hseg : f b ∈ segment ℝ v (f T) := by
      rw [segment_eq_image']
      refine ⟨b/T,⟨(div_pos hbp hT).le,((div_lt_one hT).mpr hbT).le⟩,?_⟩
      simp [f,smul_smul,hT.ne']
    have contains := (F.exposed.convex (convex_convexHull _ _)).segment_subset hvi hF hseg
    exact proper_face_excludes_interior F.exposed F.proper contains (hi b bj)
  · rw [hw'] at hF
    exact endne hF

theorem no_ten_vertex_skew {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hn : (interior (convexHull ℝ s)).Nonempty)
    (hno : ∀ y ∈ interior (convexHull ℝ s), ¬ ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i)) :
    skewLink (vertexLinkRays s v) := by
  intro d hd a b c ha hb hc
  by_contra! hne
  let G := vertexLinkRays s v
  let U : Finset Space := {a,b,c}
  have hU : ∀ u ∈ U, shortMaximum G d u := by
    intro u hu
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have count : 3 ≤ U.card := by simp [U,hne.1,hne.2.1,hne.2.2]
  let S := {x : Space | ∀ u ∈ U, shortMaximum G x u}
  have hspec := vertexLinkRays_spec s.toFinite hv hn
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ z in 𝓝 x, ∀ u ∈ (U : Set Space), shortMaximum G z u
    rw [U.finite_toSet.eventually_all]
    exact fun u hu ↦ (short_maximum_open hspec.1 u).mem_nhds (hx u hu)
  obtain ⟨w,hw,hvne,far⟩ := farthest_generator (v := v) hn
  have hcone : d ∈ ConvexCone.hull ℝ (outgoingVectors s v) :=
    hspec.2.2.2.2.1 ▸ interior_subset hd
  obtain ⟨x,hx,hxi,hline⟩ := admissible_interior_ray (w := w) hn hcone ho hU
    (fun r hr z ↦ by simp only [S,mem_ofPred_eq,short_maximum_smul_iff hr])
  have nx : x ≠ 0 := fun h ↦ hline (h ▸ (Submodule.zero_mem _))
  obtain ⟨T,T1,hend,hbd,hi⟩ := ray_exit s.toFinite (hv.subset (mem_singleton v)) nx hxi
  have Tpos := zero_lt_one.trans T1
  have endne : v + T • x ≠ w := by
    intro e
    have eq : T • x = w-v := by rw [← e]; abel
    apply hline
    have mem : T • x ∈ Submodule.span ℝ ({w-v} : Set Space) := by
      rw [eq]
      exact Submodule.subset_span (mem_singleton _)
    have h := (Submodule.span ℝ ({w-v} : Set Space)).smul_mem T⁻¹ mem
    simpa [smul_smul,Tpos.ne'] using h
  exact ray_contradiction hv hw hvne far nx endne Tpos hend hbd hi U count hx hno

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

theorem polytope_direction_in_cone {s : Set Space} {v y : Space} (hy : y ∈ convexHull ℝ s) (hne : y ≠ v) :
    y-v ∈ ConvexCone.hull ℝ (outgoingVectors s v) := by
  let C := ConvexCone.hull ℝ (outgoingVectors s v)
  let A := {x : Space | x = v ∨ x-v ∈ C}
  have sub : s ⊆ A := by
    intro x hx
    by_cases h : x = v
    · exact Or.inl h
    · exact Or.inr (ConvexCone.subset_hull ⟨x,⟨hx,h⟩,rfl⟩)
  have hc : Convex ℝ A := by
    apply convex_iff_openSegment_subset.mpr
    intro x hx z hz a ha
    obtain ⟨p,q,hp,hq,hpq,rfl⟩ := ha
    have eq : p • x + q • z - v = p • (x-v) + q • (z-v) := by
      conv_lhs => rw [← one_smul ℝ v,← hpq]
      module
    change _ = v ∨ _ ∈ C
    rw [eq]
    rcases hx with rfl | hx <;> rcases hz with he | hz
    · left
      rw [he,← add_smul,hpq,one_smul]
    · right
      simpa using C.smul_mem hq hz
    · right
      simpa [he] using C.smul_mem hp hx
    · exact Or.inr (C.add_mem (C.smul_mem hp hx) (C.smul_mem hq hz))
  exact (convexHull_min sub hc hy).resolve_left hne

private theorem positive_products_cone {G : Set Space} {d : Space} :
    (∀ a ∈ ConvexCone.hull ℝ G, 0 < ⟪a,d⟫) ↔ ∀ a ∈ G, 0 < ⟪a,d⟫ := by
  refine ⟨fun h a ha ↦ h a (ConvexCone.subset_hull ha),?_⟩
  let C : ConvexCone ℝ Space := {
    carrier := {a | 0 < ⟪a,d⟫}
    smul_mem' := fun t ht a ha ↦ by
      change 0 < ⟪t • a,d⟫
      rw [real_inner_smul_left]
      exact mul_pos ht ha
    add_mem' := fun a ha b hb ↦ by
      change 0 < ⟪a+b,d⟫
      rw [inner_add_left]
      exact add_pos ha hb }
  intro h a ha
  exact ConvexCone.hull_min (C := C) h ha

theorem strict_vertex_iff_link {s : Set Space} (hs : s.Finite) {v y : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty) (hne : v ≠ y) :
    strictNormal (convexHull ℝ s) y v ↔ ∀ u ∈ vertexLinkRays s v, 0 < ⟪u,y-v⟫ := by
  have hh : leastFace (convexHull ℝ s) v = {v} := Subset.antisymm (leastFace_subset hv rfl)
    (singleton_subset_iff.mpr (mem_leastFace _ _))
  rw [← positive_products_cone,(vertexLinkRays_spec hs hv hn).2.2.2.2.1,positive_products_cone]
  refine ((and_iff_left hh).symm.trans (strict_vertex_iff_products (hv.subset rfl) hne)).trans ?_
  constructor
  · rintro h _ ⟨a,⟨ha,hne⟩,rfl⟩
    rw [real_inner_comm]
    exact h a ha hne
  · intro h a ha hne
    rw [real_inner_comm]
    exact h _ ⟨a,⟨ha,hne⟩,rfl⟩

theorem marked_selectors_at_vertex {s : Set Space} (hs : s.Finite) {v : Space}
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hsk : skewLink (vertexLinkRays s v)) :
    ∃ a ∈ vertexLinkRays s v, ∃ b ∈ vertexLinkRays s v, a ≠ b ∧ ⟪a,b⟫ < 0 ∧
      (∀ u ∈ vertexLinkRays s v, nonobtuse (vertexLinkRays s v) u ↔ u = a ∨ u = b) ∧
      ∀ y ∈ convexHull ℝ s, y ≠ v →
        (0 < ⟪a,y-v⟫ ∨ 0 < ⟪b,y-v⟫) ∧
        (strictNormal (convexHull ℝ s) y v ↔ 0 < ⟪a,y-v⟫ ∧ 0 < ⟪b,y-v⟫) := by
  obtain ⟨hfin,hu,he,hp,hc,hfull⟩ := vertexLinkRays_spec hs hv hn
  obtain ⟨a,ha,b,hb,hne,hA,hB,hclass,_,hab,core,pos⟩ :=
    skewLink_classification hfin hu he hp hfull hsk
  refine ⟨a,ha,b,hb,hne,hab,fun u hu ↦ ⟨hclass u hu,fun h ↦ h.elim (fun h ↦ h ▸ hA) (fun h ↦ h ▸ hB)⟩,?_⟩
  intro y hy hyn
  have hd : y-v ∈ ConvexCone.hull ℝ (vertexLinkRays s v) := hc.symm ▸ polytope_direction_in_cone hy hyn
  have hh := pos _ hd
  rw [real_inner_comm,inner_add_left] at hh
  exact ⟨by by_contra! h; linarith [h.1,h.2],
    (strict_vertex_iff_link hs hv hn hyn.symm).trans (core _ hd)⟩

end OMA.TenNormals

/-! ## Marked edge incidences and their endpoint directions -/

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

variable {s : Set Space}

private theorem normalized_extreme_injective {P : Set Space} {v a b : Space}
    (hv : v ∈ P) (ha : a ∈ polygonVertices P) (hb : b ∈ polygonVertices P)
    (an : a ≠ v) (bn : b ≠ v) (eq : ‖a-v‖⁻¹ • (a-v) = ‖b-v‖⁻¹ • (b-v)) : a = b := by
  have one {x y : Space} (hx : x ∈ polygonVertices P) (hy : y ∈ P) (hn : x ≠ v) (hn' : y ≠ v)
      (hlen : ‖x-v‖ ≤ ‖y-v‖) (h : ‖x-v‖⁻¹ • (x-v) = ‖y-v‖⁻¹ • (y-v)) : x = y := by
    have nx := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have ny := norm_pos_iff.mpr (sub_ne_zero.mpr hn')
    have he := congrArg (fun z : Space ↦ ‖x-v‖ • z) h
    simp only [smul_smul,mul_inv_cancel₀ nx.ne',one_smul] at he
    have hs : x ∈ segment ℝ v y := by
      rw [segment_eq_image']
      exact ⟨_,⟨mul_nonneg nx.le (inv_pos.mpr ny).le,(by simpa [← div_eq_mul_inv,div_le_one ny] using hlen)⟩,
        by dsimp only; rw [← he]; abel⟩
    exact ((mem_extremePoints_iff_forall_segment.mp hx).2 v hv y hy hs).resolve_left hn.symm |>.symm
  rcases le_total ‖a-v‖ ‖b-v‖ with h | h
  · exact one ha (extremePoints_subset hb) an bn h eq
  · exact (one hb (extremePoints_subset ha) bn an h eq.symm).symm

/-- An endpoint description of an edge, obtained from its two extreme vertices. -/
structure EdgeEndpoints (P E : Set Space) where
  a : Space
  b : Space
  ne : a ≠ b
  seg : E = segment ℝ a b
  vertices : E ∩ polygonVertices P = {a,b}

noncomputable def edgeEnds (hs : s.Finite) (E : polygonEdges (convexHull ℝ s)) :
    EdgeEndpoints (convexHull ℝ s) E.val := Classical.choice (by
  obtain ⟨a,b,hn,hs,hv⟩ := affineDim_one_vertices hs E.property
  exact ⟨⟨a,b,hn,hs,hv⟩⟩)

namespace EdgeEndpoints

variable {P E : Set Space} (e : EdgeEndpoints P E)

def atEnd (i : Fin 2) := if i = 0 then e.a else e.b

theorem mem_vertices (i : Fin 2) : e.atEnd i ∈ E ∩ polygonVertices P := by
  rw [e.vertices]
  fin_cases i <;> simp [atEnd]

theorem atEnd_injective : Function.Injective e.atEnd := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [atEnd,e.ne,e.ne.symm]

theorem rev_ne (i : Fin 2) : e.atEnd (1-i) ≠ e.atEnd i := by
  fin_cases i <;> simp [atEnd,e.ne,e.ne.symm]

theorem ends_seg (i : Fin 2) : E = segment ℝ (e.atEnd i) (e.atEnd (1-i)) := by
  fin_cases i <;> simp [atEnd,e.seg,segment_symm (𝕜 := ℝ) e.b e.a]

noncomputable def ray (i : Fin 2) : Space :=
  ‖e.atEnd (1-i) - e.atEnd i‖⁻¹ • (e.atEnd (1-i) - e.atEnd i)

theorem ray_mem (hs : s.Finite) {F : Set Space} (e : EdgeEndpoints (convexHull ℝ s) F)
    (hF : F ∈ polygonEdges (convexHull ℝ s)) (i : Fin 2) :
    e.ray i ∈ vertexLinkRays s (e.atEnd i) := by
  rw [vertexLinkRays_eq_edges hs ((finite_vertex_iff_exposed hs).mp (e.mem_vertices i).2)]
  exact ⟨F,⟨hF,(e.mem_vertices i).1⟩,_,e.mem_vertices _,e.rev_ne i,rfl⟩

end EdgeEndpoints

def physicallyMarked (hs : s.Finite) (E : polygonEdges (convexHull ℝ s)) :=
  let e := edgeEnds hs E
  nonobtuse (vertexLinkRays s (e.atEnd 0)) (e.ray 0)

theorem physicallyMarked_iff (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (E : polygonEdges (convexHull ℝ s)) (i : Fin 2) :
    physicallyMarked hs E ↔ nonobtuse (vertexLinkRays s ((edgeEnds hs E).atEnd i)) ((edgeEnds hs E).ray i) := by
  let e := edgeEnds hs E
  fin_cases i
  · rfl
  · exact nonobtuse_at_opposite_endpoint hs ((finite_vertex_iff_exposed hs).mp (e.mem_vertices 0).2)
      ((finite_vertex_iff_exposed hs).mp (e.mem_vertices 1).2) hn e.ne.symm

def markedPhysicalEdges (hs : s.Finite) := {E : polygonEdges (convexHull ℝ s) // physicallyMarked hs E}

noncomputable def markedStart (hs : s.Finite) (p : markedPhysicalEdges hs × Fin 2) :
    polygonVertices (convexHull ℝ s) :=
  ⟨(edgeEnds hs p.1.val).atEnd p.2,((edgeEnds hs p.1.val).mem_vertices p.2).2⟩

noncomputable def markedIncidenceRays (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (v : polygonVertices (convexHull ℝ s)) :
    {p // markedStart hs p = v} ≃ {u ∈ vertexLinkRays s v | nonobtuse (vertexLinkRays s v) u} := by
  let V := polygonVertices (convexHull ℝ s)
  let fiber := {p // markedStart hs p = v}
  have start (p : fiber) : (edgeEnds hs p.val.1.val).atEnd p.val.2 = v.val := congrArg Subtype.val p.property
  let f (p : fiber) : {u ∈ vertexLinkRays s v | nonobtuse (vertexLinkRays s v) u} :=
    ⟨(edgeEnds hs p.val.1.val).ray p.val.2,by
      constructor
      · exact start p ▸ (edgeEnds hs p.val.1.val).ray_mem hs p.val.1.val.property p.val.2
      · exact start p ▸ (physicallyMarked_iff hs hn _ p.val.2).mp p.val.1.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hh
    let ep := edgeEnds hs p.val.1.val
    let eq := edgeEnds hs q.val.1.val
    let i := p.val.2
    let j := q.val.2
    have he : ep.ray i = eq.ray j := congrArg Subtype.val hh
    have sp : ep.atEnd i = v.val := start p
    have sq : eq.atEnd j = v.val := start q
    unfold EdgeEndpoints.ray at he
    rw [sp,sq] at he
    have other := normalized_extreme_injective (extremePoints_subset v.property)
      (ep.mem_vertices (1-i)).2 (eq.mem_vertices (1-j)).2 (sp ▸ ep.rev_ne i) (sq ▸ eq.rev_ne j) he
    have same : p.val.1.val.val = q.val.1.val.val := by rw [ep.ends_seg i,eq.ends_seg j,sp,sq,other]
    have se : p.val.1 = q.val.1 := Subtype.ext (Subtype.ext same)
    have idx : i = j := by
      have h : ep.atEnd i = ep.atEnd j := by
        calc _ = v.val := sp
             _ = eq.atEnd j := sq.symm
             _ = ep.atEnd j := congrArg (fun E : markedPhysicalEdges hs ↦ (edgeEnds hs E.val).atEnd j) se.symm
      exact ep.atEnd_injective h
    exact Subtype.ext (Prod.ext se idx)
  · rintro ⟨u,hu,hum⟩
    obtain ⟨w,hw,hne,hE,dir⟩ := vertex_ray_segment hs ((finite_vertex_iff_exposed hs).mp v.property) hu
    let E : polygonEdges (convexHull ℝ s) := ⟨segment ℝ v.val w,hE⟩
    let e := edgeEnds hs E
    have vv : v.val ∈ E.val ∩ V := ⟨left_mem_segment ℝ v.val w,v.property⟩
    have ww : w ∈ E.val ∩ V := ⟨right_mem_segment ℝ v.val w,hw⟩
    change v.val ∈ E.val ∩ polygonVertices (convexHull ℝ s) at vv
    change w ∈ E.val ∩ polygonVertices (convexHull ℝ s) at ww
    rw [e.vertices] at vv ww
    have ends : ∃ i : Fin 2, e.atEnd i = v.val ∧ e.atEnd (1-i) = w := by
      rcases vv with va | vb <;> rcases ww with wa | wb
      · exact (hne (wa.trans va.symm)).elim
      · exact ⟨0,va.symm,(mem_singleton_iff.mp wb).symm⟩
      · exact ⟨1,(mem_singleton_iff.mp vb).symm,wa.symm⟩
      · exact (hne ((mem_singleton_iff.mp wb).trans (mem_singleton_iff.mp vb).symm)).elim
    obtain ⟨i,hi,hj⟩ := ends
    have ray : e.ray i = u := by rw [EdgeEndpoints.ray,hi,hj,dir]
    have mark := (physicallyMarked_iff hs hn E i).mpr (show nonobtuse (vertexLinkRays s (e.atEnd i)) (e.ray i) by rwa [hi,ray])
    exact ⟨⟨(⟨E,mark⟩,i),Subtype.ext hi⟩,Subtype.ext ray⟩

theorem two_marked_incident_edges (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (v : polygonVertices (convexHull ℝ s)) (hk : skewLink (vertexLinkRays s v)) :
    Nat.card {p // markedStart hs p = v} = 2 := by
  rw [Nat.card_congr (markedIncidenceRays hs hn v)]
  exact two_marked_rays hs ((finite_vertex_iff_exposed hs).mp v.property) hn hk

noncomputable def markedFiberOrder (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (v : polygonVertices (convexHull ℝ s)) (hk : skewLink (vertexLinkRays s v)) :
    Fin 2 ≃ {p // markedStart hs p = v} := by
  let _ := (finite_edges hs).to_subtype
  let _ : Finite (markedPhysicalEdges hs) := Subtype.finite
  exact (Finite.equivFinOfCardEq (two_marked_incident_edges hs hn v hk)).symm

noncomputable def markedEndpointBijection (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v)) :
    polygonVertices (convexHull ℝ s) × Fin 2 ≃ markedPhysicalEdges hs × Fin 2 :=
  (Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight
    (fun v ↦ markedFiberOrder hs hn v (hk v v.property))).trans (Equiv.sigmaFiberEquiv (markedStart hs)))

theorem markedEndpointBijection_start (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v))
    (v : polygonVertices (convexHull ℝ s)) (i : Fin 2) :
    markedStart hs (markedEndpointBijection hs hn hk (v,i)) = v :=
  (markedFiberOrder hs hn v (hk v v.property) i).property

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

variable {s : Set Space} [Finite s]

noncomputable def edgeProperFace (hn : (interior (convexHull ℝ s)).Nonempty)
    (E : polygonEdges (convexHull ℝ s)) : ProperFace s :=
  ⟨E.val,E.property.1,⟨_,((edgeEnds s.toFinite E).mem_vertices 0).1⟩,fun h ↦ by
    have hh := E.property.2
    rw [h,affineDim_full hn] at hh
    contradiction⟩

noncomputable def endpointPositive (hs : s.Finite) (y : Space) (p : markedPhysicalEdges hs × Fin 2) : Prop :=
  let e := edgeEnds hs p.1.val
  0 < ⟪y-e.atEnd p.2,e.ray p.2⟫

private theorem unit_slope_sign {v w y : Space} (hn : w ≠ v) :
    0 < ⟪y-v,‖w-v‖⁻¹ • (w-v)⟫ ↔ 0 < ⟪y-v,w-v⟫ := by
  rw [real_inner_smul_right]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

theorem marked_edge_double_positive {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (X : markedPhysicalEdges s.toFinite) :
    activeFace y (edgeProperFace ⟨y,hy⟩ X.val) ↔
      endpointPositive s.toFinite y (X,0) ∧ endpointPositive s.toFinite y (X,1) := by
  let e := edgeEnds s.toFinite X.val
  let v := e.a
  let w := e.b
  let H := edgeProperFace ⟨y,hy⟩ X.val
  have hn : w ≠ v := e.ne.symm
  have len : 0 < ‖w-v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  have vv : v ∈ polygonVertices (convexHull ℝ s) := (e.mem_vertices 0).2
  have ww : w ∈ polygonVertices (convexHull ℝ s) := (e.mem_vertices 1).2
  have E : H.carrier = segment ℝ v w := e.seg
  have rev : ⟪y-w,v-w⟫ = ‖w-v‖ ^ 2 - ⟪y-v,w-v⟫ := by
    rw [← neg_sub w v,inner_neg_right,show y-w = (y-v) - (w-v) by abel,
      inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  change activeFace y H ↔ 0 < ⟪y-v,‖w-v‖⁻¹ • (w-v)⟫ ∧ 0 < ⟪y-w,‖v-w‖⁻¹ • (v-w)⟫
  rw [unit_slope_sign hn,unit_slope_sign hn.symm,rev,sub_pos]
  constructor
  · intro h
    let q := faceFoot H y
    have qE : q ∈ segment ℝ v w := E ▸ (show q ∈ H.carrier from (faceData H).foot_mem _)
    obtain ⟨t,ht,eq⟩ := (segment_eq_image' ℝ v w ▸ qE : q ∈ (fun t : ℝ ↦ v+t • (w-v)) '' Icc 0 1)
    change v + t • (w-v) = q at eq
    have distinct (x : Space) (hx : x ∈ polygonVertices (convexHull ℝ s)) : q ≠ x := by
      intro he
      have hh := leastFace_subset ((finite_vertex_iff_exposed s.toFinite).mp hx) (mem_singleton x)
      have hd : H.carrier ⊆ {x} := h.2 ▸ (he.symm ▸ hh)
      have dim := affineDim_eq_zero_iff.mpr (show H.carrier.Subsingleton from fun _ ha _ hb ↦ (mem_singleton_iff.mp (hd ha)).trans (mem_singleton_iff.mp (hd hb)).symm)
      exact (by decide : (1:ℕ) ≠ 0) (X.val.property.2.symm.trans dim)
    have t0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact distinct v vv (by simpa using eq.symm))
    have t1 : t < 1 := ht.2.lt_of_ne (by rintro rfl; exact distinct w ww (by simpa using eq.symm))
    have ortho := token_orthogonal s.toFinite (faceData H) H.exposed y
    have hw := ortho w (h.2 ▸ (e.mem_vertices 1).1)
    have hv := ortho v (h.2 ▸ (e.mem_vertices 0).1)
    change ⟪y-q,w-q⟫ = 0 at hw
    change ⟪y-q,v-q⟫ = 0 at hv
    have hz : ⟪y-q,w-v⟫ = 0 := by rw [show w-v = (w-q)-(v-q) by abel,inner_sub_right,hw,hv,sub_zero]
    have hp : ⟪y-v,w-v⟫ = t * ‖w-v‖ ^ 2 := by
      rw [show y-v = (y-q) + t • (w-v) by rw [← eq]; abel,inner_add_left,hz,
        real_inner_smul_left,real_inner_self_eq_norm_sq,zero_add]
    rw [hp]
    exact ⟨mul_pos t0 len,by simpa using mul_lt_mul_of_pos_right t1 len⟩
  · rintro ⟨hp,hq⟩
    let t := ⟪y-v,w-v⟫ / ‖w-v‖ ^ 2
    let q := v+t • (w-v)
    have hqE : q ∈ openSegment ℝ v w := by
      rw [openSegment_eq_image']
      exact ⟨t,⟨div_pos hp len,(div_lt_one len).mpr hq⟩,rfl⟩
    have orth : ⟪y-q,w-v⟫ = 0 := by
      rw [show y-q = (y-v) - t • (w-v) by dsimp [q]; abel,inner_sub_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,div_mul_cancel₀ _ len.ne',sub_self]
    have eEdge : segment ℝ v w ∈ polygonEdges (convexHull ℝ s) := e.seg ▸ X.val.property
    have st := marked_edge_foot_strict ((finite_vertex_iff_exposed s.toFinite).mp vv) hn eEdge X.property hy hqE orth
    have hl := leastFace_open_edge s.toFinite eEdge.1 hqE
    have same := E.trans hl.symm
    have foot : faceFoot H y = q := (strict_receives_iff st (faceData H) H.exposed).mpr same
    change strictNormal _ y (faceFoot H y) ∧ _
    rw [foot]
    exact ⟨st,same⟩

theorem strict_vertex_count {y : Space} (hy : y ∈ interior (convexHull ℝ s)) :
    strictFaceCount (s := s) y 0 = {v ∈ polygonVertices (convexHull ℝ s) | strictNormal (convexHull ℝ s) y v}.ncard := by
  let A := Finset.univ.filter (fun H : ProperFace s ↦ activeFace y H ∧ faceDim H = 0)
  let B := {v ∈ polygonVertices (convexHull ℝ s) | strictNormal (convexHull ℝ s) y v}
  let f (H : A) := faceFoot H.val y
  have sing (H : A) : H.val.carrier = {f H} :=
    (affineDim_eq_zero_iff.mp (Finset.mem_filter.mp H.property).2.2).eq_singleton_of_mem ((faceData H.val).foot_mem _)
  let g (H : A) : B := ⟨f H,((sing H ▸ H.val.exposed : IsExposed ℝ _ {f H}).isExtreme.mem_extremePoints),
    (Finset.mem_filter.mp H.property).2.1.1⟩
  have bij : Function.Bijective g := by
    constructor
    · intro H K he
      exact Subtype.ext (ProperFace.ext_carrier ((sing H).trans ((congrArg (fun z : B ↦ ({z.val} : Set Space)) he).trans (sing K).symm)))
    · rintro ⟨v,hv,st⟩
      let F := (strictBasesEquiv (interior_subset hy)).symm ⟨v,st⟩
      have foot : faceFoot F.val y = v := congrArg Subtype.val
        ((strictBasesEquiv (interior_subset hy)).apply_symm_apply ⟨v,st⟩)
      have hd : faceDim F.val = 0 := by
        apply affineDim_eq_zero_iff.mpr
        have sub : F.val.carrier ⊆ {v} := by
          rw [F.property.2,foot]
          exact leastFace_subset ((finite_vertex_iff_exposed s.toFinite).mp hv) (mem_singleton v)
        exact fun _ ha _ hb ↦ (mem_singleton_iff.mp (sub ha)).trans (mem_singleton_iff.mp (sub hb)).symm
      exact ⟨⟨F.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.property,hd⟩⟩,Subtype.ext foot⟩
  change A.card = B.ncard
  calc A.card = Nat.card A := by simp
       _ = Nat.card B := Nat.card_congr (Equiv.ofBijective g bij)

private theorem double_positive_vertex {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v))
    (v : polygonVertices (convexHull ℝ s)) :
    let inc := markedEndpointBijection s.toFinite ⟨y,hy⟩ hk
    let pos (i : Fin 2) := endpointPositive s.toFinite y (inc (v,i))
    (pos 0 ∨ pos 1) ∧ (pos 0 ∧ pos 1 ↔ strictNormal (convexHull ℝ s) y v) := by
  let V := polygonVertices (convexHull ℝ s)
  let inc := markedEndpointBijection s.toFinite ⟨y,hy⟩ hk
  let pos (i : Fin 2) := endpointPositive s.toFinite y (inc (v,i))
  let M := {u ∈ vertexLinkRays s v | nonobtuse (vertexLinkRays s v) u}
  let e : Fin 2 ≃ M := (markedFiberOrder s.toFinite ⟨y,hy⟩ v (hk v v.property)).trans
    (markedIncidenceRays s.toFinite ⟨y,hy⟩ v)
  have link (i : Fin 2) : pos i ↔ 0 < ⟪(e i).val,y-v.val⟫ := by
    let p := inc (v,i)
    let ends := edgeEnds s.toFinite p.1.val
    have start : ends.atEnd p.2 = v.val := congrArg Subtype.val
      (markedEndpointBijection_start s.toFinite ⟨y,hy⟩ hk v i)
    change 0 < ⟪y-ends.atEnd p.2,ends.ray p.2⟫ ↔ 0 < ⟪ends.ray p.2,y-v.val⟫
    rw [start,real_inner_comm]
  have hv := (finite_vertex_iff_exposed s.toFinite).mp v.property
  have neq : y ≠ v.val := by
    rintro rfl
    apply proper_face_excludes_interior hv _ (mem_singleton _) hy
    intro eq
    have h := affineDim_full (s := s) ⟨_,hy⟩
    rw [← eq,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v.val))] at h
    contradiction
  obtain ⟨a,ha,b,hb,_,_,clas,normal⟩ := marked_selectors_at_vertex s.toFinite hv ⟨y,hy⟩ (hk v v.property)
  let A : M := ⟨a,ha,(clas a ha).mpr (Or.inl rfl)⟩
  let B : M := ⟨b,hb,(clas b hb).mpr (Or.inr rfl)⟩
  have cover (i : Fin 2) : (e i).val = a ∨ (e i).val = b :=
    (clas _ (e i).property.1).mp (e i).property.2
  obtain ⟨either,both⟩ := normal y (interior_subset hy) neq
  have ca (p : M) (h : 0 < ⟪p.val,y-v.val⟫) : pos 0 ∨ pos 1 := by
    have val := (link (e.symm p)).mpr (by simpa using h)
    have hz : e.symm p = 0 ∨ e.symm p = 1 := by omega
    rcases hz with he | he
    · exact Or.inl (he ▸ val)
    · exact Or.inr (he ▸ val)
  refine ⟨either.elim (ca A) (ca B),?_⟩
  change pos 0 ∧ pos 1 ↔ _
  rw [both]
  constructor
  · intro h
    have all (p : M) : 0 < ⟪p.val,y-v.val⟫ := by
      obtain ⟨i,rfl⟩ := e.surjective p
      apply (link i).mp
      fin_cases i
      · exact h.1
      · exact h.2
    exact ⟨all A,all B⟩
  · intro h
    have all (i : Fin 2) : pos i := (link i).mpr ((cover i).elim (fun h₁ ↦ h₁ ▸ h.1) (fun h₂ ↦ h₂ ▸ h.2))
    exact ⟨all 0,all 1⟩

theorem marked_cycle_count {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v)) :
    Nat.card {X : markedPhysicalEdges s.toFinite // activeFace y (edgeProperFace ⟨y,hy⟩ X.val)} =
      strictFaceCount (s := s) y 0 := by
  let V := polygonVertices (convexHull ℝ s)
  let E := markedPhysicalEdges s.toFinite
  let _ : Finite (polygonEdges (convexHull ℝ s)) := (finite_edges s.toFinite).to_subtype
  let _ : Finite E := Subtype.finite
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype V := (finite_vertices s.toFinite).fintype
  let inc := markedEndpointBijection s.toFinite ⟨y,hy⟩ hk
  let f := endpointPositive s.toFinite y
  have vertex (v : V) := double_positive_vertex hy hk v
  have edge (X : E) : f (X,0) ∨ f (X,1) := by
    let e := edgeEnds s.toFinite X.val
    change 0 < ⟪y-e.a,‖e.b-e.a‖⁻¹ • (e.b-e.a)⟫ ∨ 0 < ⟪y-e.b,‖e.a-e.b‖⁻¹ • (e.a-e.b)⟫
    rw [unit_slope_sign e.ne.symm,unit_slope_sign e.ne]
    exact outgoing_edge_products e.ne
  have eq := marked_pair_count (V := V) (E := E) inc f (fun v ↦ (vertex v).1) edge
  have count (α : Type) [Fintype α] (p : α → Prop) [DecidablePred p] :
      Nat.card {x // p x} = ∑ x, if p x then 1 else 0 := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  have vc := strict_vertex_count hy
  let equivV : {v : V // strictNormal (convexHull ℝ s) y v} ≃
      {v ∈ V | strictNormal (convexHull ℝ s) y v} := {
    toFun v := ⟨v.val.val,v.val.property,v.property⟩
    invFun v := ⟨⟨v.val,v.property.1⟩,v.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [show strictFaceCount (s := s) y 0 = Nat.card {v : V // strictNormal (convexHull ℝ s) y v} from
    vc.trans (Nat.card_congr equivV).symm]
  rw [count E,count V]
  calc
    _ = ∑ X : E, if f (X,0) ∧ f (X,1) then 1 else 0 := Finset.sum_congr rfl fun X _ ↦
      if_congr (marked_edge_double_positive hy X) rfl rfl
    _ = _ := eq.symm.trans (Finset.sum_congr rfl fun v _ ↦ if_congr (vertex v).2 rfl rfl)

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Pointwise

/-- Each pair of support faces contributes its whole difference to the corresponding support
face of the difference body, including coincident longitudinal intervals. -/
theorem difference_support (P Q : Set Space) (l : StrongDual ℝ Space) :
    l.toExposed (P - Q) = l.toExposed P - (-l).toExposed Q := by
  ext w
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, h⟩
    refine ⟨a, ⟨ha, fun p hp ↦ ?_⟩, b, ⟨hb, fun q hq ↦ ?_⟩, rfl⟩
    · have h' := h (p - b) ⟨p, hp, b, hb, rfl⟩
      simpa using h'
    · have h' := h (a - q) ⟨a, ha, q, hq, rfl⟩
      simp only [map_sub] at h'
      change -(l q) ≤ -(l b)
      linarith
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a, ha.1, b, hb.1, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hl := ha.2 p hp
    have hr := hb.2 q hq
    simpa only [map_sub] using sub_le_sub hl (by simpa using hr : l b ≤ l q)

theorem interval_overlap {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hleft : a - d < 0) (hright : 0 < b - c) :
    let v := max a c
    v ∈ Icc a b ∧ v ∈ Icc c d ∧ (v = a ∨ v = c) ∧
      ∀ ε > (0 : ℝ), ∃ q, q ∈ Ioo a b ∧ q ∈ Ioo c d ∧ v < q ∧ q < v + ε := by
  dsimp only
  have h₁ : max a c < b := max_lt hab (by linarith)
  have h₂ : max a c < d := max_lt (by linarith) hcd
  refine ⟨⟨le_max_left _ _, h₁.le⟩, ⟨le_max_right _ _, h₂.le⟩, max_choice _ _, ?_⟩
  intro ε hε
  obtain ⟨q, hq, hq'⟩ := exists_between (lt_min (lt_min h₁ h₂) (lt_add_of_pos_right _ hε))
  rw [lt_min_iff, lt_min_iff] at hq'
  exact ⟨q, ⟨(le_max_left _ _).trans_lt hq, hq'.1.1⟩,
    ⟨(le_max_right _ _).trans_lt hq, hq'.1.2⟩, hq, hq'.2⟩

end OMA.TenNormals

/-! ## Centered contacts of the difference polytope -/

namespace OMA.TenNormals

open Set Metric
open scoped Classical RealInnerProductSpace Pointwise

variable {s : Set Space}

theorem difference_hull_interior (hn : (interior (convexHull ℝ s)).Nonempty) :
    (0 : Space) ∈ interior (convexHull ℝ (s-s)) := by
  obtain ⟨x,hx⟩ := hn
  rw [convexHull_sub]
  let e := Homeomorph.addRight (-x)
  have he : e '' convexHull ℝ s ⊆ convexHull ℝ s - convexHull ℝ s := by
    rintro z ⟨a,ha,rfl⟩
    exact ⟨a,ha,x,interior_subset hx,rfl⟩
  apply interior_mono he
  rw [← e.image_interior]
  exact ⟨x,hx,by simp [e]⟩

private theorem centered_ball_contact {P : Set Space} (hk : IsCompact P) (h0 : (0 : Space) ∈ interior P) :
    ∃ p : Space, p ≠ 0 ∧ closedBall 0 ‖p‖ ⊆ P ∧ p ∉ interior P := by
  let C := (interior P)ᶜ
  have hn : C.Nonempty := by
    apply nonempty_compl.mpr
    intro he
    exact hk.ne_univ (eq_univ_of_univ_subset (he ▸ interior_subset))
  have hc : IsClosed C := isOpen_interior.isClosed_compl
  obtain ⟨p,hp,he⟩ := hc.exists_infDist_eq_dist hn 0
  have hpos : 0 < infDist 0 C := (hc.notMem_iff_infDist_pos hn).mp (fun h ↦ h h0)
  rw [dist_zero_left] at he
  have hball : ball 0 (infDist 0 C) ⊆ P :=
    (ball_infDist_compl_subset (s := interior P)).trans interior_subset
  have hclosed := closure_minimal hball hk.isClosed
  rw [closure_ball _ hpos.ne',he] at hclosed
  exact ⟨p,norm_pos_iff.mp (he ▸ hpos),hclosed,hp⟩

/-- All supporting functionals at a contact with an inscribed centered ball have the
same exposed face. The equality case of Cauchy-Schwarz fixes their direction. -/
theorem ball_contact_support {P : Set Space} {p : Space} (hp : p ≠ 0)
    (hin : closedBall 0 ‖p‖ ⊆ P) {f : StrongDual ℝ Space} (hf : f ≠ 0)
    (hmax : ∀ a ∈ P, f a ≤ f p) : f.toExposed P = (innerSL ℝ p).toExposed P := by
  let u := (InnerProductSpace.toDual ℝ Space).symm f
  have eval (x : Space) : ⟪u,x⟫ = f x := InnerProductSpace.toDual_symm_apply
  have hu : u ≠ 0 := by
    intro he
    apply hf
    ext x
    change f x = 0
    simp [← eval,he]
  have hu' := norm_pos_iff.mpr hu
  have hp' := norm_pos_iff.mpr hp
  let a := (‖p‖ / ‖u‖) • u
  have ha : a ∈ P := hin (by simp [a,norm_smul,hu'.ne',mem_closedBall])
  have hmax' := hmax a ha
  rw [← eval,← eval] at hmax'
  have eq : ⟪u,p⟫ = ‖u‖ * ‖p‖ := by
    apply le_antisymm (real_inner_le_norm _ _)
    change ⟪u,(‖p‖ / ‖u‖) • u⟫ ≤ _ at hmax'
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hmax'
    calc
      ‖u‖ * ‖p‖ = (‖p‖ / ‖u‖) * ‖u‖ ^ 2 := by field_simp
      _ ≤ _ := hmax'
  have dir := inner_eq_norm_mul_iff_real.mp eq
  have hcomp (x : Space) : ‖p‖ * f x = ‖u‖ * ⟪p,x⟫ := by
    simpa only [real_inner_smul_left,eval] using congrArg (fun z : Space ↦ ⟪z,x⟫) dir
  have le (x y : Space) : f x ≤ f y ↔ ⟪p,x⟫ ≤ ⟪p,y⟫ := by
    rw [← mul_le_mul_iff_right₀ hp',hcomp,hcomp,mul_le_mul_iff_right₀ hu']
  ext x
  exact and_congr_right (fun _ ↦ forall₂_congr fun a _ ↦ le a x)

theorem maximal_proper_face_dim {F : Set Space} (hs : s.Finite)
    (hn : (interior (convexHull ℝ s)).Nonempty) (hf : IsExposed ℝ (convexHull ℝ s) F)
    (hne : F.Nonempty) (hproper : F ≠ convexHull ℝ s)
    (hmax : ∀ G, IsExposed ℝ (convexHull ℝ s) G → G ≠ convexHull ℝ s → F ⊆ G → F = G) :
    affineDim F = 2 := by
  let P := convexHull ℝ s
  have h3 := affineDim_full hn
  have hd := exposed_affineDim_lt hf hne hproper
  have two_facets (E : Set Space) (hE : E ∈ polygonEdges P) :
      ∃ G, IsExposed ℝ P G ∧ affineDim G = 2 ∧ E ⊆ G := by
    have hc := edge_two_facets hs h3 hE
    have hg : (facetsOver P E).Nonempty := by
      by_contra! hem
      rw [hem,ncard_empty] at hc
      contradiction
    exact hg
  by_cases h2 : affineDim F = 2
  · exact h2
  by_cases h1 : affineDim F = 1
  · obtain ⟨G,hG,dG,sub⟩ := two_facets F ⟨hf,h1⟩
    exact (hmax G hG (fun eq ↦ by rw [eq,h3] at dG; contradiction) sub) ▸ dG
  obtain ⟨v,hv⟩ := hne
  have eq := (affineDim_eq_zero_iff.mp (show affineDim F = 0 by omega)).eq_singleton_of_mem hv
  subst F
  have ds := vertexSection_dim hf (by omega)
  rw [vertexSection_eq] at ds
  have hr : (sectionGenerators s v).Finite := (hs.sdiff (t := {v})).image _
  obtain ⟨w,hw⟩ := vertices_nonempty_of_dim_pos hr (by omega)
  rw [← vertexSection_eq] at hw
  obtain ⟨E,hE⟩ := (edgeSectionVertexEquiv hs hf).symm ⟨w,hw⟩
  obtain ⟨G,hG,dG,sub⟩ := two_facets E hE.1
  exact (hmax G hG (fun eq ↦ by rw [eq,h3] at dG; contradiction)
    (singleton_subset_iff.mpr (sub hE.2))) ▸ dG

theorem centered_ball_strict_facet (hs : s.Finite) {p : Space} (hp : p ≠ 0)
    (hball : closedBall 0 ‖p‖ ⊆ convexHull ℝ s) (h0 : (0 : Space) ∈ interior (convexHull ℝ s))
    (hbd : p ∉ interior (convexHull ℝ s)) :
    strictNormal (convexHull ℝ s) 0 p ∧ affineDim (leastFace (convexHull ℝ s) p) = 2 := by
  let P := convexHull ℝ s
  let F := leastFace P p
  have hpP : p ∈ P := hball (by simp [mem_closedBall])
  have hF := leastFace_exposed hs hpP
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ s) hbd ⟨0,h0⟩
  let E := (innerSL ℝ p).toExposed P
  have he := ball_contact_support hp hball hf hmax
  have hpE : p ∈ E := by
    change p ∈ (innerSL ℝ p).toExposed (convexHull ℝ s)
    rw [← he]
    exact ⟨hpP,hmax⟩
  have hproper : E ≠ P := by
    intro eq
    have hz : (0 : Space) ∈ E := eq ▸ interior_subset h0
    have low := hz.2 p hpP
    change ⟪p,p⟫ ≤ ⟪p,0⟫ at low
    rw [inner_zero_right] at low
    exact (real_inner_self_pos.mpr hp).not_ge low
  have eq_face (G : Set Space) (hG : IsExposed ℝ P G) (hg : G ≠ P) (hpG : p ∈ G) : G = E := by
    obtain ⟨l,hl⟩ := hG ⟨_,hpG⟩
    change G = l.toExposed P at hl
    have hn : l ≠ 0 := by
      rintro rfl
      apply hg
      rw [hl]
      ext x
      simp [ContinuousLinearMap.toExposed]
    exact hl.trans (ball_contact_support hp hball hn ((hl ▸ hpG : p ∈ l.toExposed P).2))
  have hsub : F ⊆ E := leastFace_subset ContinuousLinearMap.toExposed.isExposed hpE
  have hFP : F ≠ P := fun eq ↦ hproper (Subset.antisymm
    ContinuousLinearMap.toExposed.isExposed.subset (eq ▸ hsub))
  have eq := eq_face F hF hFP (mem_leastFace _ _)
  refine ⟨⟨⟨hpP,hp,fun x hx ↦ ?_⟩,by simpa only [sub_zero] using eq⟩,?_⟩
  · rw [sub_zero,inner_sub_right,sub_nonpos]
    exact hpE.2 x hx
  · apply maximal_proper_face_dim hs ⟨0,h0⟩ hF ⟨p,mem_leastFace _ _⟩ hFP
    exact fun G hG hg hsub ↦ eq.trans (eq_face G hG hg (hsub (mem_leastFace _ _))).symm

private theorem nonzero_ne_antipode {p : Space} (hp : p ≠ 0) : p ≠ -p := by
  intro h
  have he := congrArg (fun x : Space ↦ ⟪p,x⟫) h
  simp only [inner_neg_right] at he
  linarith [real_inner_self_pos.mpr hp]

private theorem diff_neg_mem {A : Set Space} {p : Space} (hp : p ∈ A - A) : -p ∈ A - A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hp
  exact ⟨b,hb,a,ha,(neg_sub a b).symm⟩

theorem difference_center_counts (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty) :
    let _ := (hs.sub hs).to_subtype
    2 ≤ strictFaceCount (s := s-s) 0 2 ∧ 2 ≤ strictFaceCount (s := s-s) 0 0 ∧
    2 ≤ strictFaceCount (s := s-s) 0 1 := by
  let T := s-s
  let P := convexHull ℝ T
  have ht : T.Finite := hs.sub hs
  let _ : Finite T := ht.to_subtype
  have h0 : (0 : Space) ∈ interior P := difference_hull_interior hn
  have reflP {x : Space} (hx : x ∈ P) : -x ∈ P := by
    change -x ∈ convexHull ℝ (s-s)
    rw [convexHull_sub]
    apply diff_neg_mem
    rwa [← convexHull_sub]
  have pre : (Homeomorph.neg Space) ⁻¹' P = P := by
    ext x
    exact ⟨fun h ↦ neg_neg x ▸ reflP h,fun h ↦ reflP h⟩
  obtain ⟨p,hp,hball,hbd⟩ := centered_ball_contact (ht.isCompact_convexHull ℝ) h0
  have hm := centered_ball_strict_facet ht hp hball h0 hbd
  have hb' : -p ∉ interior P := by
    intro hi
    have H : p ∈ (Homeomorph.neg Space) ⁻¹' interior P := hi
    rw [(Homeomorph.neg Space).preimage_interior,pre] at H
    exact hbd H
  have hn' := centered_ball_strict_facet ht (neg_ne_zero.mpr hp) (by rwa [norm_neg]) h0 hb'
  have facets := two_strict_by_dimension (interior_subset h0) (nonzero_ne_antipode hp) hm.1 hn'.1 hm.2 hn'.2
  have tne : T.Nonempty := convexHull_nonempty_iff.mp ⟨0,interior_subset h0⟩
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image T (fun x : Space ↦ ‖x‖) ht tne
  have ball : P ⊆ closedBall 0 ‖v‖ :=
    convexHull_min (fun x hx ↦ by simpa [mem_closedBall] using hmax x hx) (convex_closedBall _ _)
  have pl : ‖p‖ ≤ ‖v‖ := by simpa [mem_closedBall] using ball (hball (show p ∈ closedBall 0 ‖p‖ by simp [mem_closedBall]))
  have hv0 := norm_pos_iff.mp ((norm_pos_iff.mpr hp).trans_le pl)
  have far {w : Space} (hw : w ∈ P) (hw0 : w ≠ 0) (hwv : ‖w‖ = ‖v‖) :
      strictNormal P 0 w ∧ leastFace P w = {w} := by
    apply strict_vertex_of_products hw hw0
    intro a ha hne
    have h := farthest_strict (y := 0) hne (by simpa [hwv] using hmax a ha)
    simpa only [sub_zero,zero_sub,inner_neg_left,neg_pos] using h
  have hvP := subset_convexHull ℝ T hv
  have hw := far hvP hv0 rfl
  have hw' := far (reflP hvP) (neg_ne_zero.mpr hv0) (norm_neg v)
  have vertices := two_strict_by_dimension (interior_subset h0) (nonzero_ne_antipode hv0) hw.1 hw'.1
    (hw.2 ▸ affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v)))
    (hw'.2 ▸ affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := -v)))
  have he := (strict_count_relations h0).1
  exact ⟨facets,vertices,by omega⟩

theorem difference_strict_edge (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∃ p, strictNormal (convexHull ℝ (s-s)) 0 p ∧
      leastFace (convexHull ℝ (s-s)) p ∈ polygonEdges (convexHull ℝ (s-s)) := by
  let _ := (hs.sub hs).to_subtype
  have h := (difference_center_counts hs hn).2.2
  obtain ⟨F,hF⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h)
  obtain ⟨ha,hd⟩ := (Finset.mem_filter.mp hF).2
  refine ⟨faceFoot F 0,ha.1,leastFace_exposed (hs.sub hs) ha.1.1.1,?_⟩
  exact ha.2 ▸ hd

end OMA.TenNormals

/-! ## Opposite supports in the original polytope -/

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology Pointwise

structure OppositeEdge (s : Set Space) where
  vertex : Space
  lo : Space
  hi : Space
  contact : Space
  advance : Space
  exposedVertex : IsExposed ℝ (convexHull ℝ s) {vertex}
  edge : segment ℝ lo hi ∈ polygonEdges (convexHull ℝ s)
  distinct : lo ≠ hi
  outside : vertex ∉ segment ℝ lo hi
  foot : contact ∈ segment ℝ lo hi
  support : (innerSL ℝ (contact-vertex)).toExposed (convexHull ℝ s) = segment ℝ lo hi
  interiorFoot : advance ∈ openSegment ℝ lo hi
  core : ∀ x ∈ s, x ≠ vertex → 0 < ⟪advance-vertex,x-vertex⟫

private theorem segment_rank {a b : Space} (h : a ≠ b) : affineDim (segment ℝ a b) = 1 := by
  rw [affineDim,← convexHull_pair,affineSpan_convexHull,direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (sub_ne_zero.mpr h)

private theorem line_coordinate {p e x y : Space} {a b : ℝ} (he : e ≠ 0)
    (hx : x = p+a • e) (hy : y = p+b • e) : ⟪e,x⟫ ≤ ⟪e,y⟫ ↔ a ≤ b := by
  rw [hx,hy,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    add_le_add_iff_left,mul_le_mul_iff_left₀ (real_inner_self_pos.mpr he)]

/-- Select the left endpoint of the second support interval. The first interval
straddles its perpendicular projection and extends a positive distance to the right. -/
private theorem oriented_opposite_edge {s : Set Space} (hs : s.Finite)
    {p e : Space} (hp : p ≠ 0) (he : e ≠ 0) (A B : Set Space)
    (hA : A = (innerSL ℝ p).toExposed (convexHull ℝ s))
    (hB : B = (-(innerSL ℝ p)).toExposed (convexHull ℝ s))
    (line : ∀ a ∈ A, ∀ b ∈ B, ∃ t : ℝ, a-b = p+t • e)
    {v a b : Space} (hv : v ∈ B) (ha : a ∈ A) (hb : b ∈ A)
    (vmin : ∀ x ∈ B, ⟪e,v⟫ ≤ ⟪e,x⟫) (amin : ∀ x ∈ A, ⟪e,a⟫ ≤ ⟪e,x⟫)
    (amax : ∀ x ∈ A, ⟪e,x⟫ ≤ ⟪e,b⟫)
    (left : ⟪e,a⟫ ≤ ⟪e,v⟫ + ⟪e,p⟫) (right : ⟪e,v⟫ + ⟪e,p⟫ < ⟪e,b⟫) :
    Nonempty (OppositeEdge s) := by
  let P := convexHull ℝ s
  let g := innerSL ℝ e
  have hexA : IsExposed ℝ P A := hA.symm ▸ ContinuousLinearMap.toExposed.isExposed
  have hexB : IsExposed ℝ P B := hB.symm ▸ ContinuousLinearMap.toExposed.isExposed
  have chart (x : Space) (hx : x ∈ A) : ∃ t : ℝ, x = (v+p)+t • e := by
    obtain ⟨t,ht⟩ := line x hx v hv
    exact ⟨t,by rw [sub_eq_iff_eq_add.mp ht]; abel⟩
  have uniqueB {x : Space} (hx : x ∈ B) (eq : g x = g v) : x = v := by
    obtain ⟨u,hu⟩ := line a ha x hx
    obtain ⟨t,ht⟩ := line a ha v hv
    have same : g (a-x) = g (a-v) := by simp [map_sub,eq]
    change ⟪e,a-x⟫ = ⟪e,a-v⟫ at same
    rw [hu,ht,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      add_right_inj,mul_left_inj' (real_inner_self_pos.mpr he).ne'] at same
    exact sub_right_inj.mp (hu.trans ((same ▸ ht).symm))
  have vv : IsExposed ℝ P {v} := by
    apply exposed_trans_finite hs hexB
    intro _
    refine ⟨-g,Set.ext fun x ↦ ?_⟩
    change x = v ↔ x ∈ B ∧ ∀ z ∈ B, -g z ≤ -g x
    exact ⟨fun h ↦ h ▸ ⟨hv,fun z hz ↦ neg_le_neg (vmin z hz)⟩,fun ⟨hx,h⟩ ↦
      uniqueB hx (le_antisymm (neg_le_neg_iff.mp (h v hv)) (vmin x hx))⟩
  obtain ⟨l,hl⟩ := chart a ha
  obtain ⟨r,hr⟩ := chart b hb
  have L : l ≤ 0 := by
    rw [hl,inner_add_right,inner_add_right,real_inner_smul_right] at left
    nlinarith [real_inner_self_pos.mpr he]
  have R : 0 < r := by
    rw [hr,inner_add_right,inner_add_right,real_inner_smul_right] at right
    nlinarith [real_inner_self_pos.mpr he]
  have hlt : l < r := L.trans_lt R
  let point (t : ℝ) := v+p+t • e
  have point_eq (t : ℝ) : point t = a+((t-l)/(r-l)) • (b-a) := by
    have delta : b-a = (r-l) • e := by rw [hr,hl,sub_smul]; abel
    rw [delta,smul_smul,div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'),hl]
    dsimp [point]
    module
  have seg (t : ℝ) (ht : t ∈ Icc l r) : point t ∈ segment ℝ a b := by
    rw [segment_eq_image']
    exact ⟨_,⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])⟩,(point_eq t).symm⟩
  have openSeg (t : ℝ) (ht : t ∈ Ioo l r) : point t ∈ openSegment ℝ a b := by
    rw [openSegment_eq_image']
    exact ⟨_,⟨div_pos (sub_pos.mpr ht.1) (sub_pos.mpr hlt),
      (div_lt_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])⟩,(point_eq t).symm⟩
  have eqA : A = segment ℝ a b := by
    apply Subset.antisymm _ ((hexA.convex (convex_convexHull _ _)).segment_subset ha hb)
    intro x hx
    obtain ⟨t,ht⟩ := chart x hx
    exact ht.symm ▸ seg t ⟨(line_coordinate he hl ht).mp (amin x hx),(line_coordinate he ht hr).mp (amax x hx)⟩
  have ne : a ≠ b := fun h ↦ (left.trans_lt right).ne (h ▸ rfl)
  let q := v+p
  have qmem : q ∈ A := eqA.symm ▸ (by simpa [point,q] using seg 0 ⟨L,R.le⟩ : q ∈ segment ℝ a b)
  have out : v ∉ A := by
    intro h
    have le := (hA ▸ h : v ∈ (innerSL ℝ p).toExposed P).2 q (hexA.subset qmem)
    change ⟪p,v+p⟫ ≤ ⟪p,v⟫ at le
    rw [inner_add_right] at le
    linarith [real_inner_self_pos.mpr hp]
  have vminP (x : Space) (hx : x ∈ P) : ⟪p,v⟫ ≤ ⟪p,x⟫ :=
    neg_le_neg_iff.mp ((hB ▸ hv : v ∈ (-(innerSL ℝ p)).toExposed P).2 x hx)
  have st : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s, x ≠ v → 0 < ⟪point t-v,x-v⟫ := by
    rw [hs.eventually_all]
    intro x hx
    by_cases h : x ∈ B
    · by_cases eq : x = v
      · exact Eventually.of_forall fun _ hne ↦ (hne eq).elim
      have ex : ⟪e,v⟫ < ⟪e,x⟫ := lt_of_le_of_ne (vmin x h) (fun h' ↦ eq (uniqueB h h'.symm))
      have px := (hB ▸ h : x ∈ (-(innerSL ℝ p)).toExposed P).2 v (hexB.subset hv)
      have equal := le_antisymm (neg_le_neg_iff.mp px) (vminP _ (hexB.subset h))
      change ⟪p,x⟫ = ⟪p,v⟫ at equal
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht _
      rw [show point t-v = p+t • e by dsimp [point]; abel,inner_add_left,real_inner_smul_left,
        inner_sub_right,inner_sub_right,equal,sub_self,zero_add]
      exact mul_pos ht (sub_pos.mpr ex)
    · have xp := subset_convexHull ℝ s hx
      have px : ⟪p,v⟫ < ⟪p,x⟫ := lt_of_le_of_ne (vminP x xp) fun eq ↦ h (hB.symm ▸
        (show x ∈ (-(innerSL ℝ p)).toExposed P from ⟨xp,fun z hz ↦ neg_le_neg (eq.ge.trans (vminP z hz))⟩))
      have cont : Continuous (fun t : ℝ ↦ ⟪point t-v,x-v⟫) := by dsimp [point]; fun_prop
      have pos : 0 < ⟪point 0-v,x-v⟫ := by simpa [point,inner_sub_right] using sub_pos.mpr px
      exact ((continuousAt_const.eventually_lt cont.continuousAt pos).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ ↦ h
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,tp,tr,core⟩ := (ht.and (((gt_mem_nhds R).filter_mono nhdsWithin_le_nhds).and st)).exists
  have sub : q-v = p := by simp [q]
  exact ⟨⟨v,a,b,q,point t,vv,⟨eqA ▸ hexA,segment_rank ne⟩,ne,eqA ▸ out,eqA ▸ qmem,
    by rw [sub,← hA,eqA],openSeg t ⟨L.trans_lt tp,tr⟩,core⟩⟩

private theorem edge_contact_range {s : Set Space} (hs : s.Finite) {p : Space}
    {D : Set Space} (Dleast : leastFace (convexHull ℝ s) p = D)
    (hD : D ∈ polygonEdges (convexHull ℝ s)) (g : StrongDual ℝ Space) (hinj : InjOn g D) :
    (∃ x ∈ D, g x < g p) ∧ (∃ x ∈ D, g p < g x) := by
  have pm : p ∈ D := Dleast ▸ mem_leastFace _ _
  have exists_above (f : StrongDual ℝ Space) (hi : InjOn f D) : ∃ x ∈ D, f p < f x := by
    by_contra! h
    have hex : IsExposed ℝ D {p} := by
      intro _
      use f
      ext x
      exact ⟨fun eq ↦ (mem_singleton_iff.mp eq) ▸ And.intro pm h,fun hh ↦
        hi hh.1 pm (le_antisymm (h x hh.1) (hh.2 _ pm))⟩
    have sub := leastFace_subset (exposed_trans_finite hs hD.1 hex) (mem_singleton p)
    rw [Dleast] at sub
    have eq := Subset.antisymm sub (singleton_subset_iff.mpr pm)
    have hd := hD.2
    rw [eq,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := p))] at hd
    contradiction
  obtain ⟨a,ha,hh⟩ := exists_above (-g) (fun x hx y hy he ↦ hinj hx hy (neg_injective he))
  exact ⟨⟨a,ha,neg_lt_neg_iff.mp hh⟩,exists_above _ hinj⟩

theorem exists_opposite_edge {s : Set Space} (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty) :
    Nonempty (OppositeEdge s) := by
  obtain ⟨p,hp,hD⟩ := difference_strict_edge hs hn
  let P := convexHull ℝ s
  let D := leastFace (convexHull ℝ (s-s)) p
  let f := innerSL ℝ p
  let A := f.toExposed P
  let B := (-f).toExposed P
  have eq : D = A-B := by
    change leastFace _ _ = _
    rw [hp.2,sub_zero,convexHull_sub,difference_support]
  have pm : p ∈ D := mem_leastFace _ _
  have hcol : Collinear ℝ D := collinear_iff_finrank_le_one.mpr (by
    have dim : affineDim D = 1 := hD.2
    rw [affineDim,direction_affineSpan] at dim
    exact dim.le)
  obtain ⟨e,chart⟩ := (collinear_iff_of_mem pm).mp hcol
  have line (x : Space) (hx : x ∈ D) : ∃ t : ℝ, x = p+t • e := by
    obtain ⟨t,he⟩ := chart x hx
    exact ⟨t,he.trans (add_comm _ _)⟩
  have en : e ≠ 0 := by
    rintro rfl
    have hd := hD.2
    have eqD : D = {p} := Subset.antisymm (fun x hx ↦ by
      obtain ⟨t,he⟩ := line x hx
      simpa using he) (singleton_subset_iff.mpr pm)
    change affineDim D = 1 at hd
    rw [eqD,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := p))] at hd
    contradiction
  let g := innerSL ℝ e
  have hinj : InjOn g D := by
    intro x hx y hy heq
    obtain ⟨i,hi⟩ := line x hx
    obtain ⟨j,hj⟩ := line y hy
    have hij := le_antisymm ((line_coordinate en hi hj).mp heq.le) ((line_coordinate en hj hi).mp heq.ge)
    exact hi.trans (hij.symm ▸ hj.symm)
  obtain ⟨⟨below,hb,low⟩,⟨above,ha,upp⟩⟩ := edge_contact_range (hs.sub hs) rfl hD g hinj
  change below ∈ D at hb
  change above ∈ D at ha
  rw [eq] at hb ha
  obtain ⟨x₁,h₁,y₁,k₁,rfl⟩ := hb
  obtain ⟨x₂,h₂,y₂,k₂,rfl⟩ := ha
  have hP := hs.isCompact_convexHull (𝕜 := ℝ)
  have cA := (ContinuousLinearMap.toExposed.isExposed (l := f)).isCompact hP
  have cB := (ContinuousLinearMap.toExposed.isExposed (l := -f)).isCompact hP
  obtain ⟨aL,al,amin⟩ := cA.exists_isMinOn ⟨x₁,h₁⟩ g.continuous.continuousOn
  obtain ⟨aR,ar,amax⟩ := cA.exists_isMaxOn ⟨x₁,h₁⟩ g.continuous.continuousOn
  obtain ⟨bL,bl,bmin⟩ := cB.exists_isMinOn ⟨y₁,k₁⟩ g.continuous.continuousOn
  obtain ⟨bR,br,bmax⟩ := cB.exists_isMaxOn ⟨y₁,k₁⟩ g.continuous.continuousOn
  have lAB (a : Space) (ha : a ∈ A) (b : Space) (hb : b ∈ B) :
      ∃ t : ℝ, a-b = p+t • e := line _ (eq.symm ▸ ⟨a,ha,b,hb,rfl⟩)
  have aright : g bL + g p < g aR := by
    have h₁ : g bL ≤ g y₂ := bmin k₂
    have h₂ : g x₂ ≤ g aR := amax h₂
    rw [map_sub] at upp
    linarith
  have bright : g aL + g (-p) < g bR := by
    have h₁ : g aL ≤ g x₁ := amin h₁
    have h₂ : g y₁ ≤ g bR := bmax k₁
    rw [map_sub] at low
    rw [map_neg]
    linarith
  by_cases left : g aL ≤ g bL + g p
  · exact oriented_opposite_edge hs hp.1.2.1 en A B rfl rfl lAB bl al ar (fun _ hx ↦ bmin hx)
      (fun _ hx ↦ amin hx) (fun _ hx ↦ amax hx) left aright
  · have lBA (b : Space) (hb : b ∈ B) (a : Space) (ha : a ∈ A) :
        ∃ t : ℝ, b-a = -p + t • e := by
      obtain ⟨t,ht⟩ := lAB a ha b hb
      exact ⟨-t,by rw [← neg_sub a b,ht,neg_smul]; abel⟩
    have left' : g bL ≤ g aL + g (-p) := by rw [map_neg]; linarith
    apply oriented_opposite_edge hs (neg_ne_zero.mpr hp.1.2.1) en B A _ _ lBA al bl br
      (fun _ hx ↦ amin hx) (fun _ hx ↦ bmin hx) (fun _ hx ↦ bmax hx) left' bright
    · simp [B,f,P]
    · simp [A,f,P]

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

noncomputable def edgeParam (a b y : Space) : ℝ := ⟪y-a,b-a⟫ / ‖b-a‖ ^ 2
noncomputable def lineFoot (a b y : Space) := a + edgeParam a b y • (b-a)
noncomputable def edgeResidual (a b y : Space) := y - lineFoot a b y

def edgeOutside (s : Set Space) (a b y : Space) :=
  ∀ x ∈ s, x ∉ segment ℝ a b → 0 < ⟪edgeResidual a b y,x-a⟫

theorem edgeParam_affine (a b x y : Space) (t : ℝ) :
    edgeParam a b (x+t • (y-x)) = (1-t)*edgeParam a b x + t*edgeParam a b y := by
  simp only [edgeParam,show x+t • (y-x)-a = (x-a) + t • ((y-a)-(x-a)) by abel_nf,
    inner_add_left,real_inner_smul_left,inner_sub_left]
  ring

theorem edgeResidual_affine (a b x y : Space) (t : ℝ) :
    edgeResidual a b (x+t • (y-x)) = (1-t) • edgeResidual a b x + t • edgeResidual a b y := by
  simp only [edgeResidual,lineFoot,edgeParam_affine]
  module

theorem edgeResidual_orth {a b : Space} (hn : a ≠ b) (y : Space) :
    ⟪edgeResidual a b y,b-a⟫ = 0 := by
  rw [show edgeResidual a b y = (y-a) - edgeParam a b y • (b-a) by unfold edgeResidual lineFoot; abel,
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,edgeParam,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.symm))),sub_self]

theorem lineFoot_at {a b : Space} (hn : a ≠ b) (t : ℝ) :
    edgeParam a b (a+t • (b-a)) = t := by
  simp only [edgeParam,add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.symm)))

theorem edgeParam_mem {a b q : Space} (hn : a ≠ b) (hp : q ∈ segment ℝ a b) :
    edgeParam a b q ∈ Icc 0 1 ∧ lineFoot a b q = q := by
  obtain ⟨t,ht,rfl⟩ := (segment_eq_image' ℝ a b ▸ hp : q ∈ (fun t : ℝ ↦ a+t • (b-a)) '' Icc 0 1)
  simp [lineFoot,lineFoot_at hn,ht]

theorem edgeOutside_open {s : Set Space} (hs : s.Finite) (a b : Space) :
    IsOpen {y | edgeOutside s a b y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change ∀ᶠ z in 𝓝 y, ∀ x ∈ s, x ∉ segment ℝ a b → 0 < ⟪edgeResidual a b z,x-a⟫
  rw [hs.eventually_all]
  intro x hx
  by_cases h : x ∈ segment ℝ a b
  · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
  have hc : Continuous (fun z ↦ ⟪edgeResidual a b z,x-a⟫) := by
    unfold edgeResidual lineFoot edgeParam
    fun_prop
  exact (continuousAt_const.eventually_lt hc.continuousAt (hy x hx h)).mono fun _ hz _ ↦ hz

theorem strict_edge_by_projection {s : Set Space} [Finite s] {a b y : Space} (hn : a ≠ b)
    (hy : y ∈ interior (convexHull ℝ s)) (he : segment ℝ a b ∈ polygonEdges (convexHull ℝ s))
    (ht : edgeParam a b y ∈ Ioo 0 1) (hout : edgeOutside s a b y) :
    let H := edgeProperFace ⟨y,hy⟩ ⟨segment ℝ a b,he⟩
    activeFace y H ∧ faceFoot H y = lineFoot a b y := by
  let H := edgeProperFace ⟨y,hy⟩ ⟨segment ℝ a b,he⟩
  let q := lineFoot a b y
  have qin : q ∈ openSegment ℝ a b := openSegment_eq_image' ℝ a b ▸ ⟨_,ht,rfl⟩
  have qE := openSegment_subset_segment ℝ a b qin
  have hl := leastFace_open_edge s.toFinite he.1 qin
  have orth := edgeResidual_orth hn y
  change ⟪y-q,b-a⟫ = 0 at orth
  have shift (x : Space) : ⟪y-q,x-q⟫ = ⟪y-q,x-a⟫ := by
    rw [show x-q = (x-a) - edgeParam a b y • (b-a) by dsimp [q,lineFoot]; abel,inner_sub_right,
      real_inner_smul_right,orth,mul_zero,sub_zero]
  have st : strictNormal (convexHull ℝ s) y q := by
    apply strictNormal_of_strictOutside (he.1.subset qE)
      (fun heq ↦ proper_face_excludes_interior H.exposed H.proper qE (heq ▸ hy))
    · intro x hx
      rw [hl,segment_eq_image'] at hx
      obtain ⟨t,_,rfl⟩ := hx
      rw [shift,add_sub_cancel_left,real_inner_smul_right,orth,mul_zero]
    · intro x hx hn
      rw [hl] at hn
      change ⟪y-q,q⟫ < ⟪y-q,x⟫
      rw [← sub_pos,← inner_sub_right,shift]
      exact hout x hx hn
  have hf : faceFoot H y = q := (strict_receives_iff st (faceData H) H.exposed).mpr hl.symm
  exact ⟨by change strictNormal _ y (faceFoot H y) ∧ _; rw [hf]; exact ⟨st,hl.symm⟩,hf⟩

theorem OppositeEdge.vertex_projection {s : Set Space} (B : OppositeEdge s) :
    lineFoot B.lo B.hi B.vertex = B.contact ∧ edgeOutside s B.lo B.hi B.vertex := by
  let p := B.contact-B.vertex
  let f := innerSL ℝ p
  let E := segment ℝ B.lo B.hi
  let P := convexHull ℝ s
  have exp : f.toExposed P = E := B.support
  have ha : B.lo ∈ f.toExposed P := exp.symm ▸ left_mem_segment ℝ _ _
  have hb : B.hi ∈ f.toExposed P := exp.symm ▸ right_mem_segment ℝ _ _
  have val := le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)
  have orth : ⟪p,B.hi-B.lo⟫ = 0 := by rw [inner_sub_right]; exact sub_eq_zero.mpr val
  have par : edgeParam B.lo B.hi B.vertex = edgeParam B.lo B.hi B.contact := by
    unfold edgeParam
    rw [show B.vertex-B.lo = (B.contact-B.lo) - p by dsimp [p]; abel,inner_sub_left,orth,sub_zero]
  have foot : lineFoot B.lo B.hi B.vertex = B.contact := by
    simpa only [lineFoot,par] using (edgeParam_mem B.distinct B.foot).2
  refine ⟨foot,?_⟩
  intro x hx hnot
  change x ∉ E at hnot
  have hP := subset_convexHull ℝ s hx
  have lt : f x < f B.lo := lt_of_le_of_ne (ha.2 _ hP) (fun eq ↦ hnot (exp ▸
    (show x ∈ f.toExposed P from ⟨hP,fun w hw ↦ (ha.2 w hw).trans eq.ge⟩)))
  rw [edgeResidual,foot,← neg_sub B.contact B.vertex,inner_neg_left,neg_pos,inner_sub_right,sub_neg]
  exact lt

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

theorem lineFoot_continuous (a b : Space) : Continuous (lineFoot a b) := by
  unfold lineFoot edgeParam
  fun_prop

theorem lineFoot_of_active {a b y : Space} {H : ProperFace s} (eq : H.carrier = segment ℝ a b)
    (hn : a ≠ b) (ha : activeFace y H) : faceFoot H y = lineFoot a b y := by
  let q := faceFoot H y
  have qm : q ∈ segment ℝ a b := eq ▸ (show q ∈ H.carrier from (faceData H).foot_mem _)
  have orth := token_orthogonal s.toFinite (faceData H) H.exposed y
  have atA := orth a (ha.2 ▸ eq.symm ▸ left_mem_segment ℝ a b)
  have atB := orth b (ha.2 ▸ eq.symm ▸ right_mem_segment ℝ a b)
  change ⟪y-q,a-q⟫ = 0 at atA
  change ⟪y-q,b-q⟫ = 0 at atB
  have par : edgeParam a b y = edgeParam a b q := by
    have h : ⟪y-q,b-a⟫ = 0 := by
      rw [show b-a = (b-q)-(a-q) by abel,inner_sub_right,atB,atA,sub_zero]
    unfold edgeParam
    rw [show y-a = (y-q)+(q-a) by abel,inner_add_left,h,zero_add]
  simpa only [lineFoot,par] using (edgeParam_mem hn qm).2.symm

private theorem scale_exposed (f : StrongDual ℝ Space) {r : ℝ} (hr : 0 < r) (P : Set Space) :
    (r • f).toExposed P = f.toExposed P := by
  ext a
  change (_ ∧ ∀ x ∈ P, r * f x ≤ r * f a) ↔ _
  simp only [mul_le_mul_iff_right₀ hr]
  rfl

theorem marked_residual_exposes {a b y : Space} (ha : IsExposed ℝ (convexHull ℝ s) {a}) (hn : a ≠ b)
    (hE : segment ℝ a b ∈ polygonEdges (convexHull ℝ s))
    (mark : nonobtuse (vertexLinkRays s a) (‖b-a‖⁻¹ • (b-a))) (hy : y ∈ interior (convexHull ℝ s)) :
    (innerSL ℝ (lineFoot a b y-y)).toExposed (convexHull ℝ s) = segment ℝ a b := by
  let m := a + (1/2:ℝ) • (b-a)
  let c (t : ℝ) := m+t • (y-m)
  have mp : edgeParam a b m = 1/2 := lineFoot_at hn _
  have rm : edgeResidual a b m = 0 := by unfold edgeResidual lineFoot; rw [mp]; exact sub_self _
  have mm : m ∈ segment ℝ a b := segment_eq_image' ℝ a b ▸ ⟨1/2,by constructor <;> norm_num,rfl⟩
  have cc : Continuous (fun t ↦ edgeParam a b (c t)) := by unfold edgeParam c; fun_prop
  have hp0 : edgeParam a b (c 0) ∈ Ioo 0 1 := by simp only [c,zero_smul,add_zero,mp]; constructor <;> norm_num
  have he : ∀ᶠ t : ℝ in 𝓝 0, edgeParam a b (c t) ∈ Ioo 0 1 := cc.continuousAt (isOpen_Ioo.mem_nhds hp0)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht1,par⟩ := (pos.and (((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
    (he.filter_mono nhdsWithin_le_nhds))).exists
  have ci := (convex_convexHull ℝ s).openSegment_self_interior_subset_interior (hE.1.subset mm) hy
    (show c t ∈ openSegment ℝ m y from openSegment_eq_image' ℝ m y ▸ ⟨t,⟨ht,ht1⟩,rfl⟩)
  have foot : lineFoot a b (c t) ∈ openSegment ℝ a b := openSegment_eq_image' ℝ a b ▸ ⟨_,par,rfl⟩
  have st := marked_edge_foot_strict ha hn.symm hE mark ci foot (edgeResidual_orth hn _)
  have hh := st.2.symm.trans (leastFace_open_edge s.toFinite hE.1 foot)
  have rr : lineFoot a b (c t) - c t = t • (lineFoot a b y - y) := by
    rw [← neg_sub (c t) _,← neg_sub y (lineFoot _ _ _)]
    change -edgeResidual a b (m+t • (y-m)) = t • (-edgeResidual a b y)
    rw [edgeResidual_affine,rm,smul_zero,zero_add,smul_neg]
  rw [rr] at hh
  have map : innerSL ℝ (t • (lineFoot a b y-y)) = t • innerSL ℝ (lineFoot a b y-y) := by ext; simp
  rwa [map,scale_exposed _ ht] at hh

theorem closure_face_exposed_limit {X : Type*} [TopologicalSpace X] {y : X → Space}
    (hc : Continuous y) {A : Finset (ProperFace s)} {t : X} (ht : t ∈ closure {u | activeFacesAt s (y u) = A})
    (F : ProperFace s) (hF : F ∈ A) :
    F.carrier ⊆ (innerSL ℝ (faceFoot F (y t)-y t)).toExposed (convexHull ℝ s) := by
  intro w hw
  refine ⟨F.exposed.subset hw,?_⟩
  intro x hx
  let l (u : X) := faceFoot F (y u)-y u
  have c : Continuous l := ((faceFoot_continuous F).comp hc).sub hc
  change ⟪l t,x⟫ ≤ ⟪l t,w⟫
  apply closure_minimal (t := {u | ⟪l u,x⟫ ≤ ⟪l u,w⟫}) _
    (isClosed_le (c.inner continuous_const) (c.inner continuous_const)) ht
  intro u hu
  have ha := mem_activeFacesAt.mp ((show activeFacesAt s (y u) = A from hu).symm ▸ hF)
  have wm := ha.1.2 ▸ ha.2 ▸ hw
  exact wm.2 x hx

theorem remote_vertex_inactive {a b : Space} (ha : IsExposed ℝ (convexHull ℝ s) {a})
    (hb : IsExposed ℝ (convexHull ℝ s) {b}) (hn : a ≠ b)
    (hE : segment ℝ a b ∈ polygonEdges (convexHull ℝ s))
    (mark : nonobtuse (vertexLinkRays s a) (‖b-a‖⁻¹ • (b-a)))
    (hi : (interior (convexHull ℝ s)).Nonempty) (hk : skewLink (vertexLinkRays s b)) :
    ∀ᶠ y in 𝓝 a, ¬ strictNormal (convexHull ℝ s) y b := by
  let r := ‖a-b‖⁻¹ • (a-b)
  have hr : r ∈ vertexLinkRays s b := by
    rw [vertexLinkRays_eq_edges s.toFinite hb]
    exact ⟨segment ℝ a b,⟨hE,right_mem_segment ℝ a b⟩,a,⟨left_mem_segment ℝ a b,ha.isExtreme.mem_extremePoints⟩,hn,rfl⟩
  have marked := (nonobtuse_at_opposite_endpoint s.toFinite ha hb hi hn.symm).mp mark
  obtain ⟨x,hx,z,hz,_,obt,cl,_⟩ := marked_selectors_at_vertex s.toFinite hb hi hk
  obtain ⟨w,hw,neg⟩ : ∃ w ∈ vertexLinkRays s b, ⟪w,r⟫ < 0 := by
    rcases (cl _ hr).mp marked with he | he
    · exact ⟨z,hz,by rw [he,real_inner_comm]; exact obt⟩
    · exact ⟨x,hx,he ▸ obt⟩
  have len := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hneg : ⟪w,a-b⟫ < 0 := by
    change ⟪w,‖a-b‖⁻¹ • (a-b)⟫ < 0 at neg
    rw [real_inner_smul_right] at neg
    exact lt_of_not_ge fun h ↦ neg.not_ge (mul_nonneg (inv_nonneg.mpr len.le) h)
  have cont : Continuous (fun y : Space ↦ ⟪w,y-b⟫) := by fun_prop
  filter_upwards [cont.continuousAt.eventually_lt continuousAt_const hneg,eventually_ne_nhds hn] with y hn hy
  exact fun st ↦ hn.not_gt ((strict_vertex_iff_link s.toFinite hb hi hy.symm).mp st w hw)

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

structure MarkedArm (s : Set Space) [Finite s] (v : Space) where
  edge : markedPhysicalEdges s.toFinite
  remote : Space
  vertex : remote ∈ polygonVertices (convexHull ℝ s)
  distinct : remote ≠ v
  segment_eq : edge.val.val = segment ℝ v remote
  marked : nonobtuse (vertexLinkRays s v) (‖remote-v‖⁻¹ • (remote-v))

theorem two_marked_arms {v : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hn : (interior (convexHull ℝ s)).Nonempty) (hk : skewLink (vertexLinkRays s v)) :
    ∃ a b : MarkedArm s v, a.edge ≠ b.edge := by
  let V : polygonVertices (convexHull ℝ s) := ⟨v,hv.isExtreme.mem_extremePoints⟩
  let o := markedFiberOrder s.toFinite hn V hk
  let half (i : Fin 2) := (o i).val
  let e (i : Fin 2) := edgeEnds s.toFinite (half i).1.val
  let j (i : Fin 2) := (half i).2
  have start (i : Fin 2) : (e i).atEnd (j i) = v := congrArg Subtype.val (o i).property
  let arm (i : Fin 2) : MarkedArm s v := {
    edge := (half i).1
    remote := (e i).atEnd (1-j i)
    vertex := ((e i).mem_vertices _).2
    distinct := start i ▸ (e i).rev_ne _
    segment_eq := start i ▸ (e i).ends_seg (j i)
    marked := start i ▸ (physicallyMarked_iff s.toFinite hn _ (j i)).mp (half i).1.property }
  refine ⟨arm 0,arm 1,?_⟩
  intro eq
  have sE : (half 0).1 = (half 1).1 := eq
  have same := congrArg (fun E : markedPhysicalEdges s.toFinite ↦ (edgeEnds s.toFinite E.val).atEnd (j 1)) sE
  have idx := (e 0).atEnd_injective ((start 0).trans ((start 1).symm.trans same.symm))
  exact Fin.zero_ne_one (o.injective (Subtype.ext (Prod.ext sE idx)))

namespace MarkedArm

variable {v : Space} (A : MarkedArm s v)

noncomputable def face (hn : (interior (convexHull ℝ s)).Nonempty) := edgeProperFace hn A.edge.val

theorem incident (hn : (interior (convexHull ℝ s)).Nonempty) : v ∈ (A.face hn).carrier := by
  change v ∈ A.edge.val.val
  rw [A.segment_eq]
  exact left_mem_segment ℝ v _

theorem dim_one (hn : (interior (convexHull ℝ s)).Nonempty) : faceDim (A.face hn) = 1 := A.edge.val.property.2

theorem active_initial {z : Space} (hv : IsExposed ℝ (convexHull ℝ s) {v})
    (hz : z ∈ interior (convexHull ℝ s)) (core : ∀ x ∈ s, x ≠ v → 0 < ⟪z-v,x-v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, activeFace (v+t • (z-v)) (A.face ⟨z,hz⟩) := by
  let w := A.remote
  let f (t : ℝ) := v+t • (z-v)
  have hn : w ≠ v := A.distinct
  have dot := core w (extremePoints_convexHull_subset A.vertex) hn
  have pp : 0 < edgeParam v w z := div_pos dot (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  have coef (t : ℝ) : edgeParam v w (f t) = t*edgeParam v w z := by simp [f,edgeParam,real_inner_smul_left,mul_div_assoc]
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min 1 (1/edgeParam v w z) :=
    (gt_mem_nhds (lt_min zero_lt_one (div_pos zero_lt_one pp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht ht0
  have par : edgeParam v w (f t) ∈ Ioo 0 1 := coef t ▸ ⟨mul_pos ht0 pp,(lt_div_iff₀ pp).mp (lt_min_iff.mp ht).2⟩
  have fi := (convex_convexHull ℝ s).openSegment_self_interior_subset_interior (hv.subset (mem_singleton v)) hz
    (show f t ∈ openSegment ℝ v z from openSegment_eq_image' ℝ v z ▸ ⟨_,⟨ht0,(lt_min_iff.mp ht).1⟩,rfl⟩)
  have E := A.segment_eq ▸ A.edge.val.property
  have q : lineFoot v w (f t) ∈ openSegment ℝ v w := openSegment_eq_image' ℝ v w ▸ ⟨_,par,rfl⟩
  have st := marked_edge_foot_strict hv hn E A.marked fi q (edgeResidual_orth hn.symm _)
  have same := A.segment_eq.trans (leastFace_open_edge s.toFinite E.1 q).symm
  let H := A.face ⟨z,hz⟩
  have foot : faceFoot H (f t) = lineFoot v w (f t) := (strict_receives_iff st (faceData H) H.exposed).mpr same
  change strictNormal _ (f t) (faceFoot H (f t)) ∧ _
  rw [foot]
  exact ⟨st,same⟩

/-- A collision at the remote endpoint requires its vertex branch to be one
of the old active branches. That vertex is excluded at the initial center. -/
theorem collision_unique {X : Type*} [TopologicalSpace X] {y : X → Space}
    (hc : Continuous y) (hi : ∀ t, y t ∈ interior (convexHull ℝ s))
    (hv : IsExposed ℝ (convexHull ℝ s) {v}) (hn : (interior (convexHull ℝ s)).Nonempty)
    {S : Finset (ProperFace s)} (hA : A.face hn ∈ S) {start : X} (hs : activeFacesAt s (y start) = S)
    (remote : ¬ strictNormal (convexHull ℝ s) (y start) A.remote)
    {t : X} (ht : t ∈ closure {u | activeFacesAt s (y u) = S})
    (slope : 0 < edgeParam v A.remote (y t)) {G : ProperFace s} (hg : G ∈ S)
    (coll : faceFoot G (y t) = faceFoot (A.face hn) (y t)) : G = A.face hn := by
  let H := A.face hn
  let w := A.remote
  have he : H.carrier = segment ℝ v w := A.segment_eq
  have old {F : ProperFace s} (hf : F ∈ S) : activeFace (y start) F := mem_activeFacesAt.mp (hs.symm ▸ hf)
  have eq : faceFoot H (y t) = lineFoot v w (y t) := by
    refine closure_minimal (t := {x | faceFoot H (y x) = lineFoot v w (y x)}) ?_
      (isClosed_eq ((faceFoot_continuous H).comp hc) ((lineFoot_continuous v w).comp hc)) ht
    intro x hx
    exact lineFoot_of_active he A.distinct.symm (mem_activeFacesAt.mp ((show activeFacesAt s (y x) = S from hx).symm ▸ hA))
  have sub := closure_face_exposed_limit hc ht G hg
  rw [coll,eq,marked_residual_exposes hv A.distinct.symm (A.segment_eq ▸ A.edge.val.property) A.marked (hi t),← he] at sub
  by_contra ng
  have hd := exposed_affineDim_lt (G.exposed.mono H.exposed.subset sub) G.nonempty (fun h ↦ ng (ProperFace.ext_carrier h))
  change faceDim G < faceDim H at hd
  have d1 := A.dim_one hn
  have dg : faceDim G = 0 := by change faceDim G < faceDim (A.face hn) at hd; omega
  let q := faceFoot G (y t)
  have sing : G.carrier = {q} := (affineDim_eq_zero_iff.mp dg).eq_singleton_of_mem ((faceData G).foot_mem _)
  have eq' : q = lineFoot v w (y t) := coll.trans eq
  have qne : q ≠ v := by
    rw [eq']
    intro h
    change v + edgeParam v w (y t) • (w-v) = v at h
    exact (smul_ne_zero slope.ne' (sub_ne_zero.mpr A.distinct)) (add_eq_left.mp h)
  have qq : q ∈ polygonVertices (convexHull ℝ s) := (sing ▸ G.exposed : IsExposed ℝ _ {q}).isExtreme.mem_extremePoints
  have qm : q ∈ segment ℝ v w := he ▸ sub ((faceData G).foot_mem _)
  have qw := ((mem_extremePoints_iff_forall_segment.mp qq).2 v (hv.subset (mem_singleton v)) w
    (extremePoints_subset A.vertex) qm).resolve_left qne.symm
  have g0 : faceFoot G (y start) = w := by
    have mem : faceFoot G (y start) ∈ G.carrier := (faceData G).foot_mem _
    rw [sing] at mem
    exact (mem_singleton_iff.mp mem).trans qw.symm
  have hn := (old hg).1
  rw [g0] at hn
  exact remote hn

end MarkedArm
end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

theorem facet_pair_over_edge (hn : (interior (convexHull ℝ s)).Nonempty) (E : ProperFace s) (hE : faceDim E = 1) :
    ∃ F G : ProperFace s, F ≠ G ∧ faceDim F = 2 ∧ faceDim G = 2 ∧
      E.carrier ⊆ F.carrier ∧ E.carrier ⊆ G.carrier ∧
      ∀ H : ProperFace s, E.carrier ⊆ H.carrier → H = E ∨ H = F ∨ H = G := by
  let P := convexHull ℝ s
  have rank := affineDim_full hn
  have hc := edge_two_facets s.toFinite rank ⟨E.exposed,hE⟩
  obtain ⟨f,g,fg,eq⟩ := Set.ncard_eq_two.mp hc
  have hf : f ∈ facetsOver P E.carrier := eq.symm ▸ mem_insert _ _
  have hg : g ∈ facetsOver P E.carrier := eq.symm ▸ mem_insert_of_mem _ (mem_singleton _)
  let mk (k : Set Space) (h : k ∈ facetsOver P E.carrier) : ProperFace s :=
    ⟨k,h.1,E.nonempty.mono h.2.2,fun e ↦ by have hd := h.2.1; rw [e,rank] at hd; contradiction⟩
  refine ⟨mk f hf,mk g hg,fun h ↦ fg (congrArg ProperFace.carrier h),hf.2.1,hg.2.1,hf.2.2,hg.2.2,?_⟩
  intro H sub
  by_cases he : H = E
  · exact Or.inl he
  have hlt := exposed_affineDim_lt (E.exposed.mono H.exposed.subset sub) E.nonempty
    (fun h ↦ he (ProperFace.ext_carrier h.symm))
  change faceDim E < faceDim H at hlt
  have hd : faceDim H = 2 := by rcases faceDim_cases H with h | h | h <;> omega
  have hm : H.carrier ∈ facetsOver P E.carrier := ⟨H.exposed,hd,sub⟩
  rw [eq] at hm
  rcases hm with he | he
  · exact Or.inr (Or.inl (ProperFace.ext_carrier he))
  · exact Or.inr (Or.inr (ProperFace.ext_carrier (mem_singleton_iff.mp he)))

theorem near_edge_both_facets {q : Space} {E F G : ProperFace s}
    (least : leastFace (convexHull ℝ s) q = E.carrier)
    (de : faceDim E = 1) (df : faceDim F = 2) (dg : faceDim G = 2) (fg : F ≠ G)
    (sf : E.carrier ⊆ F.carrier) (sg : E.carrier ⊆ G.carrier)
    (classes : ∀ H : ProperFace s, E.carrier ⊆ H.carrier → H = E ∨ H = F ∨ H = G) :
    ∀ᶠ y in 𝓝 q, y ∈ interior (convexHull ℝ s) → activeFace y E → activeFace y F ∧ activeFace y G := by
  have qm : q ∈ E.carrier := least ▸ mem_leastFace _ _
  have ef : E ≠ F := fun h ↦ by rw [h,df] at de; contradiction
  have eg : E ≠ G := fun h ↦ by rw [h,dg] at de; contradiction
  have eq : Finset.univ.filter (fun H : ProperFace s ↦ q ∈ H.carrier) = {E,F,G} := by
    ext H
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h ↦ classes H (least ▸ leastFace_subset H.exposed h),fun h ↦
      h.elim (fun h ↦ h ▸ qm) (fun h ↦ h.elim (fun h ↦ h ▸ sf qm) (fun h ↦ h ▸ sg qm))⟩
  filter_upwards [eventually_incident_mass (s := s) q] with y h hy ha
  have hm := h hy
  rw [eq] at hm
  by_cases hF : activeFace y F <;> by_cases hG : activeFace y G <;>
    simp_all [activeWeight,faceWeight]

omit [Finite s] in

theorem different_facets_common_edge {E F G : ProperFace s} (de : faceDim E = 1)
    (df : faceDim F = 2) (fg : F ≠ G) (dg : faceDim G = 2)
    (sf : E.carrier ⊆ F.carrier) (sg : E.carrier ⊆ G.carrier) :
    F.carrier ∩ G.carrier = E.carrier := by
  let I := F.carrier ∩ G.carrier
  have ei : E.carrier ⊆ I := subset_inter sf sg
  have exp := F.exposed.inter G.exposed
  have ff : F.carrier ≠ G.carrier := fun h ↦ fg (ProperFace.ext_carrier h)
  have ih : I ≠ F.carrier := by
    intro he
    have sub : F.carrier ⊆ G.carrier := he ▸ inter_subset_right
    have lt := exposed_affineDim_lt (F.exposed.mono G.exposed.subset sub) F.nonempty ff
    change faceDim F < faceDim G at lt
    omega
  have upper := exposed_affineDim_lt (exp.mono F.exposed.subset inter_subset_left) (E.nonempty.mono ei) ih
  apply Eq.symm
  by_contra hn
  have low := exposed_affineDim_lt (E.exposed.mono exp.subset ei) E.nonempty hn
  change affineDim I < faceDim F at upper
  change faceDim E < affineDim I at low
  omega

end OMA.TenNormals

/-! ## The segment from the opposite vertex -/

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

/-- An interior endpoint sees the edge and its two facets, and the same edge stays
strict along the entire open segment from the opposite vertex. -/
theorem OppositeEdge.interior_endpoint (B : OppositeEdge s) (hn : (interior (convexHull ℝ s)).Nonempty)
    {E F G : ProperFace s} (eE : E.carrier = segment ℝ B.lo B.hi)
    (de : faceDim E = 1) (df : faceDim F = 2) (dg : faceDim G = 2) (fg : F ≠ G)
    (sf : E.carrier ⊆ F.carrier) (sg : E.carrier ⊆ G.carrier)
    (classes : ∀ H : ProperFace s, E.carrier ⊆ H.carrier → H = E ∨ H = F ∨ H = G) :
    ∃ z ∈ interior (convexHull ℝ s),
      (∀ x ∈ s, x ≠ B.vertex → 0 < ⟪z-B.vertex,x-B.vertex⟫) ∧ activeFace z F ∧ activeFace z G ∧
      ∀ t ∈ Ioc (0:ℝ) 1, activeFace (B.vertex+t • (z-B.vertex)) E := by
  let a := B.lo
  let b := B.hi
  let v := B.vertex
  let q := B.advance
  let P := convexHull ℝ s
  have vP : v ∈ P := B.exposedVertex.subset (mem_singleton _)
  have qrel : q ∈ openSegment ℝ a b := B.interiorFoot
  have qm := openSegment_subset_segment ℝ a b qrel
  have qP : q ∈ P := B.edge.1.subset qm
  have least := (leastFace_open_edge s.toFinite B.edge.1 qrel).trans eE.symm
  have fac := near_edge_both_facets least de df dg fg sf sg classes
  have contact := B.vertex_projection
  have openOut := edgeOutside_open s.toFinite a b
  have nearv : v ∈ closure (interior P) := (convex_convexHull ℝ s).closure_interior_eq_closure_of_nonempty_interior hn ▸ subset_closure vP
  obtain ⟨i,hi,io⟩ := ((mem_closure_iff_frequently.mp nearv).and_eventually
    (openOut.mem_nhds contact.2)).exists
  let path (t : ℝ) := q+t • (i-q)
  have cpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have tend : Tendsto path (𝓝[>] 0) (𝓝 q) := by
    rw [← show path 0 = q by simp [path]]
    exact cpath.continuousAt.continuousWithinAt
  have core : ∀ᶠ z in 𝓝 q, ∀ x ∈ s, x ≠ v → 0 < ⟪z-v,x-v⟫ := by
    rw [s.toFinite.eventually_all]
    intro x hx
    by_cases he : x = v
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    have hc : Continuous (fun z : Space ↦ ⟪z-v,x-v⟫) := by fun_prop
    exact (continuousAt_const.eventually_lt hc.continuousAt (B.core x hx he)).mono fun _ hz _ ↦ hz
  obtain ⟨r,rr,heq⟩ := (openSegment_eq_image' ℝ a b ▸ qrel : q ∈ (fun t : ℝ ↦ a+t • (b-a)) '' Ioo 0 1)
  have qp : edgeParam a b q ∈ Ioo 0 1 := by rw [← heq,lineFoot_at B.distinct]; exact rr
  have qc : Continuous (edgeParam a b) := by unfold edgeParam; fun_prop
  have qr : edgeResidual a b q = 0 := sub_eq_zero.mpr (edgeParam_mem B.distinct qm).2.symm
  have ineq : ∀ᶠ u in 𝓝[>] (0:ℝ), edgeParam a b (path u) ∈ Ioo 0 1 :=
    tend (qc.continuousAt (isOpen_Ioo.mem_nhds qp))
  have start : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 1 := (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from
    self_mem_nhdsWithin).and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have cnear : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ s, x ≠ v → 0 < ⟪path u-v,x-v⟫ := tend core
  have fnear : ∀ᶠ u : ℝ in 𝓝[>] 0, path u ∈ interior P → activeFace (path u) E →
      activeFace (path u) F ∧ activeFace (path u) G := tend fac
  obtain ⟨u,ur,cu,fu,pu⟩ := (start.and (cnear.and (fnear.and ineq))).exists
  let z := path u
  have zi : z ∈ interior P := (convex_convexHull ℝ s).openSegment_self_interior_subset_interior qP hi
    (openSegment_eq_image' ℝ q i ▸ ⟨u,ur,rfl⟩)
  have zo : edgeOutside s a b z := by
    intro x hx hxe
    change 0 < ⟪edgeResidual a b (q+u • (i-q)),x-a⟫
    rw [edgeResidual_affine,qr,smul_zero,zero_add,real_inner_smul_left]
    exact mul_pos ur.1 (io x hx hxe)
  have act (y : Space) (hy : y ∈ interior P) (par : edgeParam a b y ∈ Ioo 0 1) (out : edgeOutside s a b y) :
      activeFace y E := by
    have eq : E = edgeProperFace ⟨y,hy⟩ ⟨segment ℝ a b,B.edge⟩ := ProperFace.ext_carrier eE
    exact eq.symm ▸ (strict_edge_by_projection B.distinct hy B.edge par out).1
  obtain ⟨fA,gA⟩ := fu zi (act z zi pu zo)
  refine ⟨z,zi,cu,fA,gA,?_⟩
  have vp : edgeParam a b v ∈ Icc 0 1 := by
    have he := edgeParam_mem B.distinct B.foot
    have h := congrArg (edgeParam a b) contact.1
    change edgeParam a b (a + edgeParam a b v • (b-a)) = _ at h
    rw [lineFoot_at B.distinct] at h
    exact h.symm ▸ he.1
  intro t ht
  rcases ht.2.lt_or_eq with hlt | rfl
  swap
  · simpa using act z zi pu zo
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,hlt⟩
  refine act (v+t • (z-v)) ?_ ?_ ?_
  · exact (convex_convexHull ℝ s).openSegment_self_interior_subset_interior vP zi
      (by rw [openSegment_eq_image']; exact ⟨t,ht,rfl⟩)
  · rw [edgeParam_affine]
    change 0 < _ ∧ _ < 1
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr ht.2).le vp.1) (mul_pos ht.1 pu.1),
      by nlinarith [mul_nonneg (sub_pos.mpr ht.2).le (sub_nonneg.mpr vp.2),
        mul_pos ht.1 (sub_pos.mpr pu.2)]⟩
  · intro x hx hxe
    rw [edgeResidual_affine,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_pos (mul_pos (sub_pos.mpr ht.2) (contact.2 x hx hxe)) (mul_pos ht.1 (zo x hx hxe))

end OMA.TenNormals

namespace OMA.TenNormals

open Set
open scoped Classical RealInnerProductSpace

private theorem transverse_pair_bound {u p n x y : Space} (hu : ‖u‖ = 1) (hp : p ≠ 0) (hn : n ≠ 0)
    (up : ⟪u,p⟫ = 0) (un : ⟪u,n⟫ = 0) (pn : ⟪p,n⟫ = 0)
    (px : 0 ≤ ⟪p,x⟫) (py : 0 ≤ ⟪p,y⟫) (nx : 0 ≤ ⟪n,x⟫) (ny : 0 ≤ ⟪n,y⟫) :
    0 ≤ ⟪cornerTangent u x,cornerTangent u y⟫ := by
  let a := ‖p‖⁻¹ • p
  let b := ‖n‖⁻¹ • n
  have ha : ‖a‖ = 1 := by simp [a,norm_smul,hp]
  have hb : ‖b‖ = 1 := by simp [b,norm_smul,hn]
  have ua : ⟪u,a⟫ = 0 := by simp [a,real_inner_smul_right,up]
  have ub : ⟪u,b⟫ = 0 := by simp [b,real_inner_smul_right,un]
  have ab : ⟪a,b⟫ = 0 := by simp [a,b,real_inner_smul_right,real_inner_smul_left,pn]
  let r : Fin 3 → Space := ![u,a,b]
  have orth : Orthonormal ℝ r := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,hu,ha,hb,ua,ub,ab,inner_eq_zero_symm.mp ua,
      inner_eq_zero_symm.mp ub,inner_eq_zero_symm.mp ab]
  let basis := OrthonormalBasis.mk orth (orth.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [finrank_euclideanSpace])).ge
  have co : ⇑basis = r := OrthonormalBasis.coe_mk _ _
  have product := basis.sum_inner_mul_inner (cornerTangent u x) (cornerTangent u y)
  rw [Fin.sum_univ_three,co] at product
  change ⟪cornerTangent u x,u⟫ * ⟪u,cornerTangent u y⟫ +
    ⟪cornerTangent u x,a⟫ * ⟪a,cornerTangent u y⟫ +
    ⟪cornerTangent u x,b⟫ * ⟪b,cornerTangent u y⟫ = _ at product
  rw [← product]
  simp only [cornerTangent,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one,sub_self,zero_add,ua,ub,
    inner_eq_zero_symm.mp ua,inner_eq_zero_symm.mp ub,mul_zero,sub_zero]
  have ax : 0 ≤ ⟪x,a⟫ := by
    rw [real_inner_comm]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg p)) px |> (by simpa [a,real_inner_smul_left] using ·)
  have by' : 0 ≤ ⟪b,y⟫ := by simpa [b,real_inner_smul_left] using mul_nonneg (inv_nonneg.mpr (norm_nonneg n)) ny
  have ay : 0 ≤ ⟪a,y⟫ := by simpa [a,real_inner_smul_left] using mul_nonneg (inv_nonneg.mpr (norm_nonneg p)) py
  have bx : 0 ≤ ⟪x,b⟫ := by
    rw [real_inner_comm]
    simpa [b,real_inner_smul_left] using mul_nonneg (inv_nonneg.mpr (norm_nonneg n)) nx
  exact add_nonneg (mul_nonneg ax ay) (mul_nonneg bx by')

theorem OppositeEdge.mark_of_incident_facet {s : Set Space} [Finite s] (B : OppositeEdge s)
    (hn : (interior (convexHull ℝ s)).Nonempty) (F : ProperFace s)
    (sub : segment ℝ B.lo B.hi ⊆ F.carrier) (vf : B.vertex ∈ F.carrier) :
    physicallyMarked s.toFinite ⟨segment ℝ B.lo B.hi,B.edge⟩ := by
  let X : polygonEdges (convexHull ℝ s) := ⟨segment ℝ B.lo B.hi,B.edge⟩
  let e := edgeEnds s.toFinite X
  let a := e.a
  let b := e.b
  let u := ‖b-a‖⁻¹ • (b-a)
  let p := B.vertex-B.contact
  have ac : a ∈ X.val := (e.mem_vertices 0).1
  have bc : b ∈ X.val := (e.mem_vertices 1).1
  have hc : B.contact ∈ X.val := B.foot
  have H := B.support
  let k := innerSL ℝ (B.contact-B.vertex)
  change k.toExposed (convexHull ℝ s) = X.val at H
  have A := H.symm ▸ ac
  have C := H.symm ▸ bc
  have hh : k b = k a := le_antisymm (A.2 _ C.1) (C.2 _ A.1)
  have pneg : p = -(B.contact-B.vertex) := (neg_sub _ _).symm
  have len : ‖b-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e.ne.symm)
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,len]
  have hp : p ≠ 0 := sub_ne_zero.mpr (fun he ↦ B.outside (he ▸ B.foot))
  have up : ⟪u,p⟫ = 0 := by
    rw [real_inner_comm,pneg,inner_neg_left]
    change -k u = 0
    simp [u,map_sub,hh]
  obtain ⟨g,ge⟩ := F.exposed F.nonempty
  change F.carrier = g.toExposed (convexHull ℝ s) at ge
  have gne : g ≠ 0 := by
    rintro rfl
    apply F.proper
    rw [ge]
    ext x
    simp [ContinuousLinearMap.toExposed]
  let n := -(InnerProductSpace.toDual ℝ Space).symm g
  have ev (x : Space) : ⟪n,x⟫ = -g x := by rw [show n = _ from rfl,inner_neg_left,InnerProductSpace.toDual_symm_apply]
  have nn : n ≠ 0 := by
    intro he
    apply gne
    ext x
    have := ev x
    simpa [he] using this.symm
  have ga := ge ▸ sub ac
  have gb := ge ▸ sub bc
  have gq := ge ▸ sub hc
  have gv := ge ▸ vf
  have g1 := le_antisymm (ga.2 _ gb.1) (gb.2 _ ga.1)
  have g2 := le_antisymm (gq.2 _ gv.1) (gv.2 _ gq.1)
  have un : ⟪u,n⟫ = 0 := by rw [real_inner_comm,ev]; simp [u,map_sub,g1]
  have pn : ⟪p,n⟫ = 0 := by rw [real_inner_comm,ev]; simp [p,map_sub,g2]
  have pos (x : Space) (hx : x ∈ s) : 0 ≤ ⟪p,x-a⟫ := by
    rw [pneg,inner_neg_left,neg_nonneg,inner_sub_right,sub_nonpos]
    exact A.2 _ (subset_convexHull ℝ s hx)
  have pos' (x : Space) (hx : x ∈ s) : 0 ≤ ⟪n,x-a⟫ := by
    rw [ev,neg_nonneg,map_sub,sub_nonpos]
    exact ga.2 _ (subset_convexHull ℝ s hx)
  apply (nonobtuse_vertex_iff s.toFinite ((finite_vertex_iff_exposed s.toFinite).mp (e.mem_vertices 0).2) hn).mpr
  intro x hx y hy
  exact transverse_pair_bound hu hp nn up un pn (pos x hx) (pos y hy) (pos' x hx) (pos' y hy)

end OMA.TenNormals

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

theorem incident_facets_from_edges {v y : Space} {A B : ProperFace s} (ab : A ≠ B)
    (va : v ∈ A.carrier) (vb : v ∈ B.carrier) (da : faceDim A = 1) (db : faceDim B = 1)
    (ha : activeFace y A) (hb : activeFace y B)
    (count : (incidentStrictFaces s v y).card =
      1+2*((incidentStrictFaces s v y).filter (fun H ↦ faceDim H = 1)).card) :
    ∃ J K : ProperFace s, J ≠ K ∧ v ∈ J.carrier ∧ v ∈ K.carrier ∧
      activeFace y J ∧ activeFace y K ∧ faceDim J = 2 ∧ faceDim K = 2 := by
  let I := incidentStrictFaces s v y
  let C (k : ℕ) := I.filter (fun H ↦ faceDim H = k)
  have counts : I.card = (C 0).card + (C 1).card + (C 2).card := by
    simp only [C,Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro H _
    rcases faceDim_cases H with h | h | h <;> simp [h]
  have atMost : (C 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro H hH G hG
    have Hs := Finset.mem_filter.mp hH
    have Gs := Finset.mem_filter.mp hG
    have hhv := (Finset.mem_filter.mp Hs.1).2.1
    have hgv := (Finset.mem_filter.mp Gs.1).2.1
    exact ProperFace.ext_carrier (((affineDim_eq_zero_iff.mp Hs.2).eq_singleton_of_mem hhv).trans
      ((affineDim_eq_zero_iff.mp Gs.2).eq_singleton_of_mem hgv).symm)
  have atLeast : 1 < (C 1).card := Finset.one_lt_card.mpr
    ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,va,ha⟩,da⟩,B,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,vb,hb⟩,db⟩,ab⟩
  change I.card = 1+2*(C 1).card at count
  obtain ⟨J,hJ,K,hK,ne⟩ := Finset.one_lt_card.mp (show 1 < (C 2).card by omega)
  have j := Finset.mem_filter.mp hJ
  have k := Finset.mem_filter.mp hK
  obtain ⟨jv,ja⟩ := (Finset.mem_filter.mp j.1).2
  obtain ⟨kv,ka⟩ := (Finset.mem_filter.mp k.1).2
  exact ⟨J,K,ne,jv,kv,ja,ka,j.2,k.2⟩

theorem three_edges_saturate {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (hno : ¬∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i))
    {A B C : ProperFace s} (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (a : activeFace y A) (b : activeFace y B) (c : activeFace y C)
    (da : faceDim A = 1) (db : faceDim B = 1) (dc : faceDim C = 1) :
    (activeFacesAt s y).card = 8 ∧
    ∀ H ∈ activeFacesAt s y, faceDim H = 1 → H = A ∨ H = B ∨ H = C := by
  let S := (Finset.univ.filter fun H : ProperFace s ↦ activeFace y H ∧ faceDim H = 1)
  have sub : ({A,B,C} : Finset _) ⊆ S := by
    suffices go : ∀ F, (F = A ∨ F = B ∨ F = C) → activeFace y F ∧ faceDim F = 1 by
      intro F hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, go _ (by simpa using hF)⟩
    rintro F (rfl | rfl | rfl)
    · exact ⟨a,da⟩
    · exact ⟨b,db⟩
    · exact ⟨c,dc⟩
  have size : ({A,B,C} : Finset _).card = 3 := by simp [ab,ac,bc]
  have bound := (no_ten_bounds hy hno).2.1
  change S.card ≤ 3 at bound
  have eq := Finset.eq_of_subset_of_card_le sub (size.symm ▸ bound)
  have ct : strictFaceCount (s := s) y 1 = 3 := by change S.card = 3; rw [← eq,size]
  refine ⟨(activeFace_card y).trans ((strict_count_relations hy).2.1.trans (by rw [ct])),?_⟩
  intro H hH hd
  have hm : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_activeFacesAt.mp hH,hd⟩
  rw [← eq] at hm
  simpa using hm

theorem final_count_contradiction {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (B : OppositeEdge s)
    (hno : ¬∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i))
    (M : 2 ≤ strictFaceCount (s := s) y 0)
    (three : physicallyMarked s.toFinite ⟨segment ℝ B.lo B.hi,B.edge⟩ → 3 ≤ strictFaceCount (s := s) y 0)
    {E F G J K : ProperFace s} (eE : E.carrier = segment ℝ B.lo B.hi)
    (de : faceDim E = 1) (df : faceDim F = 2) (dg : faceDim G = 2)
    (dj : faceDim J = 2) (dk : faceDim K = 2)
    (fg : F ≠ G) (jk : J ≠ K) (jv : B.vertex ∈ J.carrier) (kv : B.vertex ∈ K.carrier)
    (sf : E.carrier ⊆ F.carrier) (sg : E.carrier ⊆ G.carrier)
    (af : activeFace y F) (ag : activeFace y G) (aj : activeFace y J) (ak : activeFace y K) : False := by
  let S := Finset.univ.filter (fun H : ProperFace s ↦ activeFace y H ∧ faceDim H = 2)
  have mem (H : ProperFace s) (ha : activeFace y H) (hd : faceDim H = 2) : H ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hd⟩
  have bound := (no_ten_bounds hy hno).2.2
  change S.card + _ ≤ 5 at bound
  have h3 (L : ProperFace s) (la : L ∈ S) (out : B.vertex ∉ L.carrier) : 3 ≤ S.card := by
    have jl : J ≠ L := fun e ↦ out (e ▸ jv)
    have kl : K ≠ L := fun e ↦ out (e ▸ kv)
    have sub : ({J,K,L} : Finset _) ⊆ S := by simp [Finset.insert_subset_iff,mem J aj dj,mem K ak dk,la]
    simpa [jk,jl,kl] using Finset.card_le_card sub
  by_cases marked : physicallyMarked s.toFinite ⟨segment ℝ B.lo B.hi,B.edge⟩
  · have m3 := three marked
    by_cases vF : B.vertex ∈ F.carrier
    · have vG : B.vertex ∉ G.carrier := fun h ↦ B.outside
        (eE ▸ different_facets_common_edge de df fg dg sf sg ▸ (show B.vertex ∈ F.carrier ∩ G.carrier from ⟨vF,h⟩))
      have hh := h3 G (mem G ag dg) vG
      omega
    · have hh := h3 F (mem F af df) vF
      omega
  · have notF : B.vertex ∉ F.carrier := fun h ↦ marked (B.mark_of_incident_facet ⟨y,hy⟩ F (eE ▸ sf) h)
    have notG : B.vertex ∉ G.carrier := fun h ↦ marked (B.mark_of_incident_facet ⟨y,hy⟩ G (eE ▸ sg) h)
    have jf : J ≠ F := fun e ↦ notF (e ▸ jv)
    have jg : J ≠ G := fun e ↦ notG (e ▸ jv)
    have kf : K ≠ F := fun e ↦ notF (e ▸ kv)
    have kg : K ≠ G := fun e ↦ notG (e ▸ kv)
    have sub : ({J,K,F,G} : Finset _) ⊆ S := by simp [Finset.insert_subset_iff,mem J aj dj,mem K ak dk,mem F af df,mem G ag dg]
    have m4 : 4 ≤ S.card := by simpa [jk,jf,jg,kf,kg,fg] using Finset.card_le_card sub
    omega

end OMA.TenNormals

namespace OMA.TenNormals

open OMA.S_arxiv_2406_01773 Set

theorem to_coordinate_witness {n : ℕ} (p : Fin n → Point)
    (h : ∀ s : Set Space, s.Finite → (interior (convexHull ℝ s)).Nonempty →
      ∃ y ∈ interior (convexHull ℝ s), ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i))
    (hP : (interior (convexHull ℝ (range p))).Nonempty) :
    ∃ y ∈ interior (convexHull ℝ (range p)), ∃ b : Fin 10 ↪ Point,
      ∀ i, IsNormalBase (convexHull ℝ (range p)) y (b i) := by
  let s := coordinates.symm '' range p
  let P := convexHull ℝ s
  have he : coordinates '' P = convexHull ℝ (range p) := by
    calc coordinates '' P = convexHull ℝ (coordinates '' s) :=
           coordinates.toLinearEquiv.toLinearMap.image_convexHull s
         _ = _ := by simp [s, ← Set.image_comp]
  have hi : coordinates '' interior P = interior (convexHull ℝ (range p)) := by
    change coordinates.toHomeomorph '' interior P = _
    rw [coordinates.toHomeomorph.image_interior]
    exact congrArg interior he
  obtain ⟨y, hy, b, hb⟩ := h s ((finite_range p).image _) (image_nonempty.mp (hi.symm ▸ hP))
  refine ⟨coordinates y, hi ▸ mem_image_of_mem coordinates hy,
    b.trans coordinates.toEquiv.toEmbedding, fun i ↦ ?_⟩
  rw [← he]
  exact (normal_coordinates P y (b i)).mpr (hb i)

end OMA.TenNormals

/-! ## Persistence and the final face count -/

namespace OMA.TenNormals

open Set Filter
open scoped Classical RealInnerProductSpace Topology

variable {s : Set Space} [Finite s]

private theorem marked_three_count {y : Space} (hy : y ∈ interior (convexHull ℝ s))
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v))
    (A B C : markedPhysicalEdges s.toFinite) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (a : activeFace y (edgeProperFace ⟨y,hy⟩ A.val)) (b : activeFace y (edgeProperFace ⟨y,hy⟩ B.val))
    (c : activeFace y (edgeProperFace ⟨y,hy⟩ C.val)) : 3 ≤ strictFaceCount (s := s) y 0 := by
  let T := {X : markedPhysicalEdges s.toFinite | activeFace y (edgeProperFace ⟨y,hy⟩ X.val)}
  let _ := (finite_edges s.toFinite).to_subtype
  let _ : Finite (markedPhysicalEdges s.toFinite) := Subtype.finite
  have sub : ({A,B,C} : Set _) ⊆ T := by
    rintro X (rfl | rfl | h)
    · exact a
    · exact b
    · exact (mem_singleton_iff.mp h) ▸ c
  rw [← marked_cycle_count hy hk]
  change 3 ≤ T.ncard
  exact (by simpa [ab,ac,bc] using Set.ncard_le_ncard sub T.toFinite)

private theorem final_segment_no_ten (B : OppositeEdge s) (hn : (interior (convexHull ℝ s)).Nonempty)
    (hno : ∀ y ∈ interior (convexHull ℝ s), ¬ ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i))
    (hk : ∀ v ∈ polygonVertices (convexHull ℝ s), skewLink (vertexLinkRays s v)) : False := by
  let P := convexHull ℝ s
  let v := B.vertex
  have hv := B.exposedVertex
  have vP : v ∈ P := hv.subset (mem_singleton _)
  let X : polygonEdges P := ⟨segment ℝ B.lo B.hi,B.edge⟩
  let E := edgeProperFace hn X
  have de : faceDim E = 1 := X.property.2
  obtain ⟨F,G,fg,df,dg,sf,sg,classes⟩ := facet_pair_over_edge hn E de
  obtain ⟨z,hz,core,af,ag,persist⟩ := B.interior_endpoint hn (E := E) rfl de df dg fg sf sg classes
  obtain ⟨arm,leg,ne⟩ := two_marked_arms hv hn (hk _ hv.isExtreme.mem_extremePoints)
  let A := arm.face hn
  let C := leg.face hn
  have ac : A ≠ C := fun h ↦ ne (Subtype.ext (Subtype.ext (congrArg ProperFace.carrier h)))
  have ae : A ≠ E := by
    intro h
    have mem : v ∈ A.carrier := arm.incident hn
    rw [h] at mem
    exact B.outside mem
  have ce : C ≠ E := by
    intro h
    have mem : v ∈ C.carrier := leg.incident hn
    rw [h] at mem
    exact B.outside mem
  have da := arm.dim_one hn
  have dc := leg.dim_one hn
  let f (t : ℝ) := v+t • (z-v)
  have cf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let J := Ioc (0:ℝ) 1
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have hi (t : ℝ) (ht : t ∈ J) : f t ∈ interior P := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (convex_convexHull ℝ s).openSegment_self_interior_subset_interior vP hz
        (show f t ∈ openSegment ℝ v z from openSegment_eq_image' ℝ v z ▸ ⟨_,⟨ht.1,h⟩,rfl⟩)
    · simpa [f] using hz
  have vz : v ≠ z := by
    intro he
    have inV : v ∈ interior P := he ▸ hz
    apply proper_face_excludes_interior hv _ (mem_singleton _) inV
    intro eq
    have hd := affineDim_full hn
    rw [← eq,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v))] at hd
    contradiction
  have vstrict (t : ℝ) (ht : 0 < t) : strictNormal P (f t) v ∧ leastFace P v = {v} := by
    apply strict_vertex_of_products vP
    · intro he
      have hh : t • (z-v) = 0 := add_eq_left.mp (show v+t • (z-v) = v from he.symm)
      exact (smul_ne_zero ht.ne' (sub_ne_zero.mpr vz.symm)) hh
    · intro x hx hne
      change 0 < ⟪v+t • (z-v)-v,x-v⟫
      rw [add_sub_cancel_left,real_inner_smul_left]
      exact mul_pos ht (core x hx hne)
  obtain ⟨w,ws,wv,wfar⟩ := farthest_generator (v := v) hn
  have wnear := farthest_vertex_near s.toFinite (subset_convexHull ℝ s ws) wv (fun x hx ↦ by
    simpa [dist_eq_norm] using wfar x (subset_convexHull ℝ s hx))
  have w0 := wnear.self_of_nhds
  have we : IsExposed ℝ P {w} := w0.2 ▸ leastFace_exposed s.toFinite w0.1.1.1
  have wp : ({w} : Set Space) ≠ P := fun eq ↦ by
    have hd := affineDim_full hn
    rw [← show {w} = convexHull ℝ s from eq,affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := w))] at hd
    contradiction
  let W : ProperFace s := ⟨{w},we,singleton_nonempty _,wp⟩
  have footW (x : Space) : faceFoot W x = w := (faceData W).foot_mem x
  have wf : ∀ᶠ x in 𝓝 v, activeFace x W := wnear.mono fun x h ↦ by
    change strictNormal _ x (faceFoot W x) ∧ _
    rw [footW]
    exact ⟨h.1,h.2.symm⟩
  have zero : f 0 = v := by simp [f]
  have tend : Tendsto f (𝓝[>] 0) (𝓝 v) := zero ▸ cf.continuousAt.continuousWithinAt
  have noRemote (a : MarkedArm s v) : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬strictNormal P (f t) a.remote :=
    tend (remote_vertex_inactive hv ((finite_vertex_iff_exposed s.toFinite).mp a.vertex) a.distinct.symm
      (a.segment_eq ▸ a.edge.val.property) a.marked hn (hk _ a.vertex))
  have evW : ∀ᶠ t : ℝ in 𝓝[>] 0, activeFace (f t) W := tend wf
  have evI : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior P →
      (incidentStrictFaces s v (f t)).card = 1+2*((incidentStrictFaces s v (f t)).filter (fun H ↦ faceDim H = 1)).card :=
    tend (eventually_incident_count hv hn)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have start : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ J := (pos.and
    ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).mono fun _ h ↦ ⟨h.1,h.2.le⟩
  obtain ⟨t,tj,aa,ca,wa,ct,ar,cr⟩ := (start.and ((arm.active_initial hv hz core).and
    ((leg.active_initial hv hz core).and (evW.and (evI.and ((noRemote arm).and (noRemote leg))))))).exists
  have atI := hi t tj
  obtain ⟨L,K,lk,lv,kv,la,ka,dl,dk⟩ := incident_facets_from_edges ac (arm.incident hn) (leg.incident hn)
    da dc aa ca (ct atI)
  let S := activeFacesAt s (f t)
  have sat := three_edges_saturate atI (hno _ atI) ac ae ce aa ca (persist t tj) da dc de
  have size : S.card = 8 := sat.1
  let path (u : J) := f u.val
  have cont : Continuous path := cf.comp continuous_subtype_val
  have hiP (u : J) := hi u.val u.property
  have hstart : activeFacesAt s (path ⟨t,tj⟩) = S := rfl
  have fixed : ∀ u : J, activeFacesAt s (path u) = S := by
    refine continue_faces_on_path cont hiP S (fun u ↦ ?_) ⟨_,hstart⟩ ?_
    · rw [size]
      exact (activeFace_card _).trans_le (no_ten_bounds (hiP u) (hno _ (hiP u))).1
    intro u hu D hD H hH coll
    have armcase (a : MarkedArm s v) (ha : a.face hn ∈ S) (no : ¬strictNormal P (f t) a.remote)
        (Q : ProperFace s) (hq : Q ∈ S) (eq : faceFoot Q (path u) = faceFoot (a.face hn) (path u)) :
        Q = a.face hn := by
      apply a.collision_unique cont hiP hv hn ha hstart no hu _ hq eq
      have dp := core a.remote (extremePoints_convexHull_subset a.vertex) a.distinct
      change 0 < edgeParam v a.remote (v+u.val • (z-v))
      simp only [edgeParam,add_sub_cancel_left,real_inner_smul_left]
      exact div_pos (mul_pos u.property.1 dp) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a.distinct)))
    have edgecase (R Q : ProperFace s) (hr : R ∈ S) (hq : Q ∈ S) (hd : faceDim R = 1)
        (eq : faceFoot Q (path u) = faceFoot R (path u)) : Q = R := by
      rcases sat.2 R hr hd with rfl | rfl | rfl
      · exact armcase arm hr ar Q hq eq
      · exact armcase leg hr cr Q hq eq
      · exact same_foot_of_active (persist u.val u.property) eq
    by_cases dimD : faceDim D = 1
    · rw [edgecase D H hD hH dimD coll]
      exact mul_self_nonneg _
    by_cases dimH : faceDim H = 1
    · rw [edgecase H D hH hD dimH coll.symm]
      exact mul_self_nonneg _
    rcases faceDim_cases D with d | d | d <;> rcases faceDim_cases H with h | h | h <;> simp_all [faceWeight]
  have endp := fixed (⟨1,zero_lt_one,le_rfl⟩ : J)
  have final : activeFacesAt s z = S := by simpa [path,f] using endp
  have remains {H : ProperFace s} (ha : activeFace (f t) H) : activeFace z H :=
    mem_activeFacesAt.mp (final.symm ▸ (show H ∈ S from mem_activeFacesAt.mpr ha))
  have wst : strictNormal P z w := footW z ▸ (remains wa).1
  have vst := vstrict 1 zero_lt_one
  have vst' : strictNormal P z v := by simpa [f] using vst.1
  have cnt := two_strict_by_dimension (interior_subset hz) wv wst vst'
    (w0.2 ▸ affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := w)))
    (vst.2 ▸ affineDim_eq_zero_iff.mpr (subsingleton_singleton (a := v)))
  apply final_count_contradiction hz B (hno z hz) cnt _ (E := E) rfl de df dg dl dk fg lk lv kv sf sg af ag
    (remains la) (remains ka)
  intro mark
  let Y : markedPhysicalEdges s.toFinite := ⟨X,mark⟩
  apply marked_three_count hz hk arm.edge leg.edge Y ne _ _ (remains aa) (remains ca) (remains (persist t tj))
  · exact fun h ↦ ae (congrArg (fun e : markedPhysicalEdges s.toFinite ↦ edgeProperFace hn e.val) h)
  · exact fun h ↦ ce (congrArg (fun e : markedPhysicalEdges s.toFinite ↦ edgeProperFace hn e.val) h)

theorem euclidean_ten_normals (s : Set Space) (hs : s.Finite) (hn : (interior (convexHull ℝ s)).Nonempty) :
    ∃ y ∈ interior (convexHull ℝ s), ∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i) := by
  let _ := hs.to_subtype
  by_contra no
  have hno (y : Space) (hy : y ∈ interior (convexHull ℝ s)) : ¬∃ b : Fin 10 ↪ Space, ∀ i, Normal (convexHull ℝ s) y (b i) :=
    fun h ↦ no ⟨y,hy,h⟩
  obtain ⟨B⟩ := exists_opposite_edge hs hn
  exact final_segment_no_ten B hn hno fun v hv ↦ no_ten_vertex_skew ((finite_vertex_iff_exposed hs).mp hv) hn hno

end OMA.TenNormals

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_01773.main := by
  intro n p
  dsimp only
  intro hp
  exact OMA.TenNormals.to_coordinate_witness p OMA.TenNormals.euclidean_ten_normals hp
