import OMAReductions.R_wp_filling_area_conjecture_R2

-- Credit: @longvvy

/-! On a connected compact surface boundary we build a simple circuit from
local charts, parametrize it by Hausdorff length, then identify the path
metric with the shorter arc length. Translation by half the length descends
to the required involutive homeomorphism. -/

open MeasureTheory Set Filter Topology OMA.S_wp_filling_area_conjecture
open scoped ENNReal ContDiff

noncomputable section
namespace FillingCircle

/-! We first check that charts agree on the edge. An immersion admits a smooth
local left inverse by projecting onto its tangent plane. If an interior point
landed on the edge in another chart, the transition would have full rank and
its last coordinate would have a local minimum. -/

variable {N : ℕ}


private lemma localLeft {φ : Plane → (EuclideanSpace ℝ (Fin N))} {u : Plane} (h : ContDiffAt ℝ ∞ φ u)
    (hi : Function.Injective (fderiv ℝ φ u)) :
    ∃ g : (EuclideanSpace ℝ (Fin N)) → Plane, DifferentiableAt ℝ g (φ u) ∧ ∀ᶠ z in 𝓝 u, g (φ z) = z := by
  obtain ⟨l, hl⟩ := (fderiv ℝ φ u).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := LinearMap.toContinuousLinearMap l
  have he : L.comp (fderiv ℝ φ u) = (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hl v
  have hd := (L.hasStrictFDerivAt (x := φ u)).comp u (h.hasStrictFDerivAt (by simp))
  rw [he] at hd
  exact ⟨(hd.localInverse _ _ _) ∘ L, hd.to_localInverse.hasFDerivAt.differentiableAt.comp
    (φ u) L.differentiableAt, hd.eventually_left_inverse⟩

variable {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane} {φ : Plane → (EuclideanSpace ℝ (Fin N))}

private lemma chartNear (h : IsChart M W φ) {u : Plane} (hu : u ∈ W ∩ upperHalf)
    {s : Set Plane} (hs : s ∈ 𝓝 u) : φ '' ((W ∩ upperHalf) ∩ s) ∈ 𝓝[M] φ u := by
  obtain ⟨U, ho, he⟩ := h.2.2.2.2.2
  have hx : φ u ∈ M ∩ U := by rw [← he]; exact ⟨u,hu,rfl⟩
  let z : ↥(W ∩ upperHalf) := ⟨u,hu⟩
  have he' : map ((W ∩ upperHalf).domRestrict φ) (𝓝 z) =
      𝓝[range ((W ∩ upperHalf).domRestrict φ)] φ u := h.2.2.2.2.1.map_nhds_eq z
  rw [range_domRestrict, he, nhdsWithin_inter_of_mem' (s := M) (a := φ u) (t := U) (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2))] at he'
  rw [← he']
  exact Filter.mem_map.mpr (Filter.mem_of_superset
    ((continuous_subtype_val (p := fun x => x ∈ W ∩ upperHalf)).continuousAt
      (x := z) |>.preimage_mem_nhds hs)
    (fun v hv => ⟨v.val, ⟨v.property, hv⟩, rfl⟩))

set_option maxHeartbeats 800000 in
private lemma interior_avoids (h : IsChart M W φ) {v : Plane}
    (hv : v ∈ W) (hp : 0 < v 1) : φ v ∉ boundary M := by
  rintro ⟨V, ψ, hψ, u, hu, h0, he⟩
  have hm : u ∈ V ∩ upperHalf := ⟨hu, h0.ge⟩
  have hs := hψ.2.1.contDiffAt (hψ.1.mem_nhds hu)
  obtain ⟨g,hg,hi⟩ := localLeft hs (hψ.2.2.1 u hm)
  have hφ := h.2.1.contDiffAt (h.1.mem_nhds hv)
  have hg' : DifferentiableAt ℝ g (φ v) := by rw [← he]; exact hg
  let F := g ∘ φ
  have hd : DifferentiableAt ℝ F v := hg'.comp v (hφ.differentiableAt (by simp))
  have hf : F v = u := by change g (φ v) = u; rw [← he]; exact hi.self_of_nhds
  have ht : Tendsto φ (𝓝 v) (𝓝[M] φ v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousAt, ?_⟩
    obtain ⟨U, -, hU⟩ := h.2.2.2.2.2
    filter_upwards [h.1.mem_nhds hv, (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).mem_nhds hp] with z hz hz'
    exact (show φ z ∈ M ∩ U by rw [← hU]; exact ⟨z, ⟨hz, le_of_lt hz'⟩, rfl⟩).1
  have H : ∀ᶠ z in 𝓝 v, ψ (F z) = φ z ∧ 0 ≤ F z 1 := by
    have he' := chartNear hψ hm (s := {z | g (ψ z) = z}) hi
    rw [he] at he'
    filter_upwards [ht he'] with z hz
    obtain ⟨w, ⟨hw,hw'⟩, heq⟩ := hz
    have hh : F z = w := by change g (φ z) = w; rw [← heq]; exact hw'
    rw [hh]
    exact ⟨heq, hw.2⟩
  have de := hs.differentiableAt (by simp)
  rw [← hf] at de
  have hcomp := (de.hasFDerivAt.comp v hd.hasFDerivAt).congr_of_eventuallyEq
    (show φ =ᶠ[𝓝 v] ψ ∘ F from H.mono fun _ hz => hz.1.symm)
  have inj : Function.Injective (fderiv ℝ F v) := by
    intro a b hab
    refine h.2.2.1 v ⟨hv,hp.le⟩ ?_
    exact (DFunLike.congr_fun hcomp.fderiv a).trans ((congrArg (fderiv ℝ ψ (F v)) hab).trans
      (DFunLike.congr_fun hcomp.fderiv b).symm)
  have surj := LinearMap.surjective_of_injective
    (f := (fderiv ℝ F v).toLinearMap) inj
  obtain ⟨a,ha⟩ := surj (EuclideanSpace.single 1 1)
  let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hmin : IsLocalMin (π ∘ F) v := by
    apply H.mono
    intro w hw
    change F v 1 ≤ F w 1
    rw [hf, h0]
    exact hw.2
  have hz := hmin.fderiv_eq_zero
  rw [(π.hasFDerivAt.comp v hd.hasFDerivAt).fderiv] at hz
  have heq : (fderiv ℝ F v a) 1 = 0 := DFunLike.congr_fun hz a
  change fderiv ℝ F v a = _ at ha
  simp [ha] at heq


private lemma compact_edge (hc : IsCompact M) (hs : IsSurfaceWithBoundary M) :
    IsCompact (boundary M) := by
  have sub : boundary M ⊆ M := by
    rintro _ ⟨W,φ,h,u,hu,h0,rfl⟩
    obtain ⟨U, -, he⟩ := h.2.2.2.2.2
    exact (show φ u ∈ M ∩ U by rw [← he]; exact ⟨u,⟨hu,h0.ge⟩,rfl⟩).1
  refine hc.of_isClosed_subset ?_ sub
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxm := closure_minimal sub hc.isClosed hx
  obtain ⟨W, φ, h, u, hu, rfl⟩ := hs x hxm
  rcases (show 0 ≤ u 1 from hu.2).eq_or_lt with h0|hp
  · exact ⟨W,φ,h,u,hu.1,h0.symm,rfl⟩
  exfalso
  have he := chartNear h hu (s := {v : Plane | 0 < v 1})
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).mem_nhds hp)
  have : NeBot (𝓝[boundary M] φ u) := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y,hy,v,⟨hv,hv'⟩,rfl⟩ := Filter.nonempty_of_mem
    (inter_mem (self_mem_nhdsWithin (a := φ u) (s := boundary M)) (nhdsWithin_mono (φ u) sub he))
  exact interior_avoids h hv.1 hv' hy


/-! A compact one-dimensional manifold without boundary is a union of circles.
Here we give the elementary arc continuation argument for a connected one. -/

section Arcs
variable {X : Type} [MetricSpace X] {B : Set X}

private structure Arc (B : Set X) where
  f : ℝ → X
  r : ℝ
  pos : 0 < r
  cont : ContinuousOn f (Icc 0 r)
  inj : InjOn f (Icc 0 r)
  into : MapsTo f (Icc 0 r) B

namespace Arc
variable (a : Arc B)

private def trace := a.f '' Icc 0 a.r
private def tail := a.f '' Ioc 0 a.r
private lemma compact : IsCompact a.trace := isCompact_Icc.image_of_continuousOn a.cont
private lemma sub : a.trace ⊆ B := a.into.image_subset
private lemma start : a.f 0 ∈ a.trace := ⟨0,⟨le_rfl,a.pos.le⟩,rfl⟩
private lemma last : a.f a.r ∈ a.trace := ⟨a.r,⟨a.pos.le,le_rfl⟩,rfl⟩
private lemma tail_sub : a.tail ⊆ a.trace := image_mono Ioc_subset_Icc_self
private lemma avoid : a.f 0 ∉ a.tail := by
  rintro ⟨t,ht,e⟩
  exact ht.1.ne' (a.inj ⟨ht.1.le,ht.2⟩ ⟨le_rfl,a.pos.le⟩ e)

private def rev : Arc B where
  f t := a.f (a.r-t)
  r := a.r
  pos := a.pos
  cont := a.cont.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  inj := fun _ hs _ ht e => sub_right_injective
    (a.inj ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ e)
  into := fun _ ht => a.into ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

private lemma rev_trace : a.rev.trace = a.trace := by
  ext x
  constructor <;> rintro ⟨t,ht,rfl⟩ <;>
    refine ⟨a.r-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
  · rfl
  · simp [rev]

private def cut (t : ℝ) (h : t ∈ Ioc 0 a.r) : Arc B where
  f := a.f
  r := t
  pos := h.1
  cont := a.cont.mono (Icc_subset_Icc_right h.2)
  inj := a.inj.mono (Icc_subset_Icc_right h.2)
  into := a.into.mono_left (Icc_subset_Icc_right h.2)

private lemma near_zero {s : Set X} (hs : s ∈ 𝓝[B] a.f 0) :
    ∃ t ∈ Ioc 0 a.r, a.f '' Icc 0 t ⊆ s := by
  have ht : Tendsto a.f (𝓝[Icc 0 a.r] 0) (𝓝[B] a.f 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨a.cont 0 ⟨le_rfl,a.pos.le⟩,
      eventually_mem_nhdsWithin.mono fun _ h => a.into h⟩
  obtain ⟨u,hu,hsu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ht hs)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min a.r (ε/2),⟨lt_min a.pos (by positivity),min_le_left _ _⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply hsu
  exact ⟨h (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
               linarith [hz.2.trans (min_le_right _ _)]),hz.1,hz.2.trans (min_le_left _ _)⟩

private lemma covers {s : Set X} (hc : IsPreconnected s) (hs : s ⊆ a.trace)
    (hx : a.f 0 ∈ s) {v : ℝ} (hv : v ∈ Ioc 0 a.r) (hy : a.f v ∈ s) :
    a.f '' Icc 0 v ⊆ s := by
  rintro _ ⟨u,hu,rfl⟩
  have h := hu.2.trans hv.2
  have sub : s ⊆ a.f '' Icc 0 u ∪ a.f '' Icc u a.r := by
    rw [← image_union, Icc_union_Icc_eq_Icc hu.1 h]
    exact hs
  obtain ⟨z,hz,⟨t,ht,et⟩,w,hw,ew⟩ := isPreconnected_closed_iff.mp hc _ _
    (isCompact_Icc.image_of_continuousOn (a.cont.mono (Icc_subset_Icc_right h))).isClosed
    (isCompact_Icc.image_of_continuousOn (a.cont.mono (Icc_subset_Icc_left hu.1))).isClosed sub
    ⟨_,hx,0,⟨le_rfl,hu.1⟩,rfl⟩ ⟨_,hy,v,⟨hu.2,hv.2⟩,rfl⟩
  have etw := a.inj ⟨ht.1,ht.2.trans h⟩ ⟨hu.1.trans hw.1,hw.2⟩ (et.trans ew.symm)
  have ht' := le_antisymm ht.2 (etw.symm ▸ hw.1 : u ≤ t)
  rwa [← ht', et]

private lemma fills {s : Set X} (hc : IsPreconnected s) (hs : s ⊆ a.trace)
    (hx : a.f 0 ∈ s) (hy : ∃ y ∈ s, y ≠ a.f 0) : s ∈ 𝓝[a.trace] a.f 0 := by
  obtain ⟨y,hy,hn⟩ := hy
  obtain ⟨v,hv,rfl⟩ := hs hy
  have hp : 0 < v := hv.1.lt_of_ne (fun h => hn (congrArg a.f h.symm))
  have hd := a.covers hc hs hx ⟨hp,hv.2⟩ hy
  have ho := (isCompact_Icc.image_of_continuousOn
    (a.cont.mono (Icc_subset_Icc_left hv.1))).isClosed.isOpen_compl
  have hm : a.f 0 ∉ a.f '' Icc v a.r :=
    fun h => a.avoid ((image_mono (Icc_subset_Ioc_left hp)) h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm), self_mem_nhdsWithin]
    with x h h'
  obtain ⟨w,hw,rfl⟩ := h'
  exact hd ⟨w,⟨hw.1, le_of_not_ge (fun e => h ⟨w,⟨e,hw.2⟩,rfl⟩)⟩,rfl⟩

private def follows (b : Arc B) :=
  a.trace ∈ 𝓝[b.trace] b.f 0 ∧ ∃ t ∈ Ioc 0 a.r, a.f '' Icc 0 t ⊆ b.trace

set_option maxHeartbeats 800000 in
private lemma aside (b c : Arc B) (e : a.f 0 = b.f 0) (e' : a.f 0 = c.f 0)
    (hd : Disjoint b.tail c.tail) (hn : b.trace ∪ c.trace ∈ 𝓝[B] a.f 0) :
    a.follows b ∨ a.follows c := by
  obtain ⟨t,ht',hsub⟩ := a.near_zero hn
  let U := a.f '' Ioc 0 t
  have hu : U ⊆ b.trace ∪ c.trace := (image_mono Ioc_subset_Icc_self).trans hsub
  have ht : U ⊆ a.tail := image_mono (Ioc_subset_Ioc_right ht'.2)
  have hx : a.f t ∈ U := ⟨t,⟨ht'.1,le_rfl⟩,rfl⟩
  have hc : IsPreconnected U := isPreconnected_Ioc.image _ (a.cont.mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht'.2)))
  have hne : ∀ y ∈ U, y ≠ a.f 0 := by
    rintro _ hy rfl
    exact a.avoid (ht hy)
  have only : ¬ (U ∩ b.trace).Nonempty ∨ ¬ (U ∩ c.trace).Nonempty := by
    by_contra! h
    obtain ⟨y,hy,hb,hc'⟩ := isPreconnected_closed_iff.mp hc _ _
      b.compact.isClosed c.compact.isClosed hu h.1 h.2
    have aux (d : Arc B) (ed : a.f 0 = d.f 0) (hm : y ∈ d.trace) : y ∈ d.tail := by
      obtain ⟨v,hv,rfl⟩ := hm
      exact ⟨v,⟨hv.1.lt_of_ne (fun eq => hne _ hy ((congrArg d.f eq.symm).trans ed.symm)),hv.2⟩,rfl⟩
    exact disjoint_left.mp hd (aux b e hb) (aux c e' hc')
  have aux (d : Arc B) (ed : a.f 0 = d.f 0) (h : U ⊆ d.trace) :
      a.follows d := by
    have hs : a.f '' Icc 0 t ⊆ d.trace := by
      rintro _ ⟨w,hw,rfl⟩
      rcases hw.1.eq_or_lt with eq|hl
      · rw [← eq,ed]; exact d.start
      · exact h ⟨w,⟨hl,hw.2⟩,rfl⟩
    have hi := isPreconnected_Icc.image _ (a.cont.mono (Icc_subset_Icc_right ht'.2))
    refine ⟨mem_of_superset (d.fills hi hs ⟨0,⟨le_rfl,ht'.1.le⟩,ed⟩
      ⟨_,⟨t,⟨ht'.1.le,le_rfl⟩,rfl⟩,by rw [← ed]; exact hne _ hx⟩)
        (image_mono (Icc_subset_Icc_right ht'.2)), t,ht',hs⟩
  rcases only with h|h
  · exact Or.inr (aux c e' fun y hy => (hu hy).resolve_left fun m => h ⟨y,hy,m⟩)
  · exact Or.inl (aux b e fun y hy => (hu hy).resolve_right fun m => h ⟨y,hy,m⟩)


private lemma separate (b : Arc B) (h : Disjoint a.tail b.tail)
    (e : a.f 0 = b.f 0) : a.trace ∩ b.trace ⊆ {a.f 0} := by
  rintro _ ⟨⟨s,hs,rfl⟩,t,ht,et⟩
  rcases hs.1.eq_or_lt with he|hp
  · rw [← he]; rfl
  rcases ht.1.eq_or_lt with he|hq
  · rw [← et,← he,← e]; rfl
  exact (disjoint_left.mp h ⟨s,⟨hp,hs.2⟩,rfl⟩ ⟨t,⟨hq,ht.2⟩,et⟩).elim

private lemma exclusive (b c : Arc B) (e : a.f 0 = c.f 0) (eb : a.f 0 = b.f 0)
    (hd : Disjoint a.tail b.tail) (ha : a.follows c) (hb : b.follows c) : False := by
  have hm := inter_mem ha.1 hb.1
  obtain ⟨u,hu,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
  obtain ⟨t,ht,hs⟩ := c.near_zero (mem_nhdsWithin_of_mem_nhds hu)
  have he : c.f t ∈ a.trace ∩ b.trace :=
    h ⟨hs ⟨t,⟨ht.1.le,le_rfl⟩,rfl⟩, t, ⟨ht.1.le,ht.2⟩,rfl⟩
  have ne : c.f t ≠ a.f 0 := by
    rw [e]
    exact fun eq => c.avoid ⟨t,ht,eq⟩
  obtain ⟨⟨s,hs',es⟩,v,hv,ev⟩ := he
  exact disjoint_left.mp hd ⟨s,⟨hs'.1.lt_of_ne (by rintro rfl; exact ne es.symm),hs'.2⟩,es⟩
    ⟨v,⟨hv.1.lt_of_ne (by rintro rfl; exact ne (ev.symm.trans eb.symm)),hv.2⟩,ev⟩

private def Atlas (B : Set X) : Prop :=
  ∀ x ∈ B, ∃ b c : Arc B, x = b.f 0 ∧ x = c.f 0 ∧
    Disjoint b.tail c.tail ∧ b.trace ∪ c.trace ∈ 𝓝[B] x

private lemma surround (b : Arc B) (atlas : Atlas B)
    (e : a.f 0 = b.f 0) (hd : Disjoint a.tail b.tail) :
    a.trace ∪ b.trace ∈ 𝓝[B] a.f 0 := by
  obtain ⟨c,d,ec,ed,h,hn⟩ := atlas _ (a.sub a.start)
  have eq := nhdsWithin_inter_of_mem' hn
  rw [inter_eq_self_of_subset_right (union_subset c.sub d.sub)] at eq
  rw [← eq]
  rw [nhdsWithin_union, Filter.mem_sup]
  rcases a.aside c d ec ed h hn with hac|had <;>
    rcases b.aside c d (e.symm.trans ec) (e.symm.trans ed) h (by rw [← e]; exact hn) with hbc|hbd
  · exact (a.exclusive b c ec e hd hac hbc).elim
  · exact ⟨by rw [ec]; exact mem_of_superset hac.1 subset_union_left,
      by rw [ed]; exact mem_of_superset hbd.1 subset_union_right⟩
  · exact ⟨by rw [ec]; exact mem_of_superset hbc.1 subset_union_right,
      by rw [ed]; exact mem_of_superset had.1 subset_union_left⟩
  · exact (a.exclusive b d ed e hd had hbd).elim

private def rest (t : ℝ) (ht : t ∈ Ico 0 a.r) : Arc B where
  f z := a.f (t+z)
  r := a.r-t
  pos := sub_pos.mpr ht.2
  cont := a.cont.comp (continuous_const.add continuous_id).continuousOn
    (fun z hz => ⟨add_nonneg ht.1 hz.1,by linarith [hz.2]⟩)
  inj := fun s hs z hz e => add_left_cancel (a.inj
    ⟨add_nonneg ht.1 hs.1,by linarith [hs.2]⟩ ⟨add_nonneg ht.1 hz.1,by linarith [hz.2]⟩ e)
  into := fun z hz => a.into ⟨add_nonneg ht.1 hz.1,by linarith [hz.2]⟩

private lemma inside (atlas : Atlas B) {t : ℝ} (ht : t ∈ Ioo 0 a.r) :
    a.trace ∈ 𝓝[B] a.f t := by
  let b := (a.cut t ⟨ht.1,ht.2.le⟩).rev
  let c := a.rest t ⟨ht.1.le,ht.2⟩
  have eb : b.f 0 = a.f t := by simp [b,rev,cut]
  have ec : c.f 0 = a.f t := by simp [c,rest]
  have dis : Disjoint b.tail c.tail := by
    rw [disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨w,hw,e⟩
    change s ∈ Ioc 0 t at hs
    change w ∈ Ioc 0 (a.r-t) at hw
    have := a.inj (show t+w ∈ Icc 0 a.r from
      ⟨add_nonneg ht.1.le hw.1.le,by linarith [hw.2]⟩)
      (show t-s ∈ Icc 0 a.r from ⟨sub_nonneg.mpr hs.2,by linarith [ht.2,hs.1]⟩) e
    linarith [hs.1,hw.1]
  rw [← eb]
  apply mem_of_superset (b.surround c atlas (eb.trans ec.symm) dis)
  apply union_subset
  · unfold b
    rw [rev_trace]
    exact image_mono (Icc_subset_Icc_right ht.2.le)
  · rintro _ ⟨w,hw,rfl⟩
    change w ∈ Icc 0 (a.r-t) at hw
    exact ⟨t+w,⟨add_nonneg ht.1.le hw.1,by linarith [hw.2]⟩,rfl⟩


private lemma splitAt {t : ℝ} (ht : t ∈ Ioo 0 a.r) (hn : a.trace ∈ 𝓝[B] a.f t) :
    ∃ b c : Arc B, a.f t = b.f 0 ∧ a.f t = c.f 0 ∧ Disjoint b.tail c.tail ∧
      b.trace ∪ c.trace ∈ 𝓝[B] a.f t ∧ b.f b.r = a.f 0 ∧ c.f c.r = a.f a.r := by
  let b := (a.cut t ⟨ht.1,ht.2.le⟩).rev
  let c := a.rest t ⟨ht.1.le,ht.2⟩
  refine ⟨b,c,by simp [b,rev,cut],by simp [c,rest],?_,?_,by simp [b,rev,cut],
    by simp [c,rest]⟩
  · rw [disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨w,hw,e⟩
    change s ∈ Ioc 0 t at hs
    change w ∈ Ioc 0 (a.r-t) at hw
    have := a.inj (show t+w ∈ Icc 0 a.r from
      ⟨add_nonneg ht.1.le hw.1.le,by linarith [hw.2]⟩)
      (show t-s ∈ Icc 0 a.r from ⟨sub_nonneg.mpr hs.2,by linarith [ht.2,hs.1]⟩) e
    linarith [hs.1,hw.1]
  · apply mem_of_superset hn
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total u t with h|h
    · left; unfold b; rw [rev_trace]; exact ⟨u,⟨hu.1,h⟩,rfl⟩
    · right; exact ⟨u-t,⟨sub_nonneg.mpr h,by change _ ≤ a.r-t; linarith [hu.2]⟩,
        by simp [c,rest]⟩

private lemma escape (b c : Arc B) (e : a.f 0 = b.f 0) (e' : a.f 0 = c.f 0)
    (hd : Disjoint b.tail c.tail) (hf : a.follows b) :
    ∃ t ∈ Ioc 0 c.r, ∀ u ∈ Ioc 0 t, c.f u ∉ a.trace := by
  obtain ⟨t,ht,htb⟩ := hf.2
  let S := a.f '' Icc t a.r
  have hs : IsClosed S := (isCompact_Icc.image_of_continuousOn
    (a.cont.mono (Icc_subset_Icc_left ht.1.le))).isClosed
  have hm : c.f 0 ∉ S := by
    rw [← e']
    exact fun h => a.avoid (image_mono (Icc_subset_Ioc_left ht.1) h)
  obtain ⟨d,hδ,h⟩ := c.near_zero (mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hm))
  refine ⟨d,hδ,?_⟩
  rintro u hu ⟨v,hv,ev⟩
  have hv' : v ≤ t := le_of_not_ge fun hv' =>
    h ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩ ⟨v,⟨hv',hv.2⟩,ev⟩
  have hy : c.f u ∈ c.tail := ⟨u,⟨hu.1,hu.2.trans hδ.2⟩,rfl⟩
  have hh := b.separate c hd (e.symm.trans e') ⟨htb ⟨v,⟨hv.1,hv'⟩,ev⟩,c.tail_sub hy⟩
  have eq : c.f u = b.f 0 := hh
  rw [eq, ← e,e'] at hy
  exact c.avoid hy

private lemma join (b : Arc B) (e : a.f a.r = b.f 0) :
    ∃ f : ℝ → X, ContinuousOn f (Icc 0 (a.r+b.r)) ∧
      (∀ x ∈ Icc 0 a.r, f x = a.f x) ∧
      (∀ x ∈ Icc a.r (a.r+b.r), f x = b.f (x-a.r)) ∧
      f '' Icc 0 (a.r+b.r) = a.trace ∪ b.trace := by
  let f := fun x => if x ≤ a.r then a.f x else b.f (x-a.r)
  have l (x) (hx : x ∈ Icc 0 a.r) : f x = a.f x := if_pos hx.2
  have r (x) (hx : x ∈ Icc a.r (a.r+b.r)) : f x = b.f (x-a.r) := by
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [f,e]
    exact if_neg h.not_ge
  have hb : a.r ≤ a.r+b.r := le_add_of_nonneg_right b.pos.le
  refine ⟨f,?_,l,r,?_⟩ <;> rw [← Icc_union_Icc_eq_Icc a.pos.le hb]
  · exact (a.cont.congr l).union_of_isClosed
      ((b.cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun x hx => ⟨sub_nonneg.mpr hx.1,by change x - a.r ≤ b.r; linarith [hx.2]⟩)).congr r)
      isClosed_Icc isClosed_Icc
  · rw [image_union, image_congr l]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x-a.r,⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩,(r x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a.r+x,⟨by linarith [hx.1],by linarith [hx.2]⟩,
        by rw [r _ ⟨by linarith [hx.1],by linarith [hx.2]⟩, add_sub_cancel_left]⟩


private lemma extend (b : Arc B) (e : a.f a.r = b.f 0)
    (hd : ∀ t ∈ Ioc 0 b.r, b.f t ∉ a.trace) :
    ∃ c : Arc B, c.trace = a.trace ∪ b.trace := by
  obtain ⟨f,hf,l,r,he⟩ := a.join b e
  have hcross (x y) (hx : x ∈ Icc 0 a.r) (hy : y ∈ Ioc a.r (a.r+b.r)) (eq : f x = f y) :
      False := by
    rw [l x hx,r y ⟨hy.1.le,hy.2⟩] at eq
    exact hd _ ⟨sub_pos.mpr hy.1,by linarith [hy.2]⟩ ⟨x,hx,eq⟩
  refine ⟨⟨f,a.r+b.r,add_pos a.pos b.pos,hf,?_,?_⟩,he⟩
  · intro x hx y hy eq
    rcases le_or_gt x a.r with h|h <;> rcases le_or_gt y a.r with k|k
    · rw [l _ ⟨hx.1,h⟩,l _ ⟨hy.1,k⟩] at eq
      exact a.inj ⟨hx.1,h⟩ ⟨hy.1,k⟩ eq
    · exact (hcross _ _ ⟨hx.1,h⟩ ⟨k,hy.2⟩ eq).elim
    · exact (hcross _ _ ⟨hy.1,k⟩ ⟨h,hx.2⟩ eq.symm).elim
    · rw [r _ ⟨h.le,hx.2⟩,r _ ⟨k.le,hy.2⟩] at eq
      exact sub_left_injective (b.inj ⟨sub_nonneg.mpr h.le,by linarith [hx.2]⟩
        ⟨sub_nonneg.mpr k.le,by linarith [hy.2]⟩ eq)
  · exact mapsTo_iff_image_subset.mpr (he.le.trans (union_subset a.sub b.sub))

set_option maxHeartbeats 800000 in
private lemma returnArc (atlas : Atlas B) (b : Arc B) (e : a.f a.r = b.f 0)
    (δ : ℝ) (hδ : δ ∈ Ioc 0 b.r) (h : ∀ u ∈ Ioc 0 δ, b.f u ∉ a.trace)
    (hmax : ∀ c : Arc B, a.trace ⊆ c.trace → b.f b.r ∉ c.trace \ a.trace) :
    ∃ c : Arc B, a.f a.r = c.f 0 ∧ a.f 0 = c.f c.r ∧
      ∀ t ∈ Ioo 0 c.r, c.f t ∉ a.trace := by
  let S := Icc δ b.r ∩ b.f ⁻¹' a.trace
  have hc : IsClosed S := (b.cont.mono (Icc_subset_Icc_left hδ.1.le)).preimage_isClosed_of_isClosed
    isClosed_Icc a.compact.isClosed
  have ne : S.Nonempty := by
    by_contra hn
    have hd (t) (ht : t ∈ Ioc 0 b.r) : b.f t ∉ a.trace := by
      rcases le_total t δ with k|k
      · exact h t ⟨ht.1,k⟩
      · exact fun m => hn ⟨t,⟨k,ht.2⟩,m⟩
    obtain ⟨c,he⟩ := a.extend b e hd
    exact hmax c (by rw [he]; exact subset_union_left) ⟨by rw [he]; exact Or.inr b.last,
      hd _ ⟨b.pos,le_rfl⟩⟩
  obtain ⟨t,ht,hm⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc δ b.r ∩ S).Nonempty from ne.imp fun _ hs => ⟨hs.1,hs⟩)
  have hp := hδ.1.trans_le ht.1.1
  have hd (w) (hw : w ∈ Ioo 0 t) : b.f w ∉ a.trace := by
    rcases le_total w δ with k|k
    · exact h w ⟨hw.1,k⟩
    · have hi : w ∈ Icc δ b.r := ⟨k,hw.2.le.trans ht.1.2⟩
      exact fun m => hw.2.not_ge (hm (show w ∈ Icc δ b.r ∩ S from ⟨hi,hi,m⟩))
  let c := b.cut t ⟨hp,ht.1.2⟩
  refine ⟨c,e,?_,hd⟩
  obtain ⟨v,hv,ev⟩ := (show b.f t ∈ a.trace from ht.2.2)
  change a.f 0 = b.f t
  rcases hv.1.eq_or_lt with eq|h0
  · rwa [eq]
  rcases hv.2.eq_or_lt with eq|hr
  · rw [eq,e] at ev
    exact (hp.ne (b.inj ⟨le_rfl,b.pos.le⟩ ⟨hp.le,ht.1.2⟩ ev)).elim
  have he : c.rev.f 0 = a.f v := by simp [c,rev,cut,ev]
  obtain ⟨u,hu,hs⟩ := c.rev.near_zero (s := a.trace) (by rw [he]; exact a.inside atlas ⟨h0,hr⟩)
  change u ∈ Ioc 0 t at hu
  exact (hd (t-u/2) ⟨by linarith [hu.2],by linarith [hu.1]⟩
    (hs ⟨u/2,⟨by linarith [hu.1],by linarith [hu.1]⟩,rfl⟩)).elim

set_option maxHeartbeats 800000 in
private lemma closedCycle (atlas : Atlas B) (hc : IsConnected B) (b : Arc B)
    (e : a.f a.r = b.f 0) (e' : a.f 0 = b.f b.r)
    (hd : ∀ t ∈ Ioo 0 b.r, b.f t ∉ a.trace) :
    a.trace ∪ b.trace = B := by
  let S := a.trace ∪ b.trace
  have hr : a.rev.f 0 = b.f 0 := by simp [rev,e]
  have hl : a.f 0 = b.rev.f 0 := by simp [rev,e']
  have near (d c : Arc B) (he : d.f 0 = c.f 0) (hs : d.trace ∪ c.trace ⊆ S)
      (h : ∀ t ∈ Ioo 0 c.r, c.f t ∉ d.trace) : S ∈ 𝓝[B] d.f 0 := by
    let k := c.cut (c.r/2) ⟨half_pos c.pos,(half_lt_self c.pos).le⟩
    have dis : Disjoint d.tail k.tail := by
      rw [disjoint_left]
      rintro _ hx ⟨u,hu,rfl⟩
      exact h u ⟨hu.1,hu.2.trans_lt (half_lt_self c.pos)⟩ (d.tail_sub hx)
    exact mem_of_superset (d.surround k atlas he dis)
      ((union_subset_union (Subset.refl _) (image_mono
        (Icc_subset_Icc_right (half_lt_self c.pos).le))).trans hs)
  have left : S ∈ 𝓝[B] a.f 0 := by
    apply near a b.rev hl (by rw [rev_trace])
    intro t ht
    change t ∈ Ioo 0 b.r at ht
    exact hd (b.r-t) ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
  have right : S ∈ 𝓝[B] b.f 0 := by
    rw [← hr]
    apply near a.rev b hr (by rw [rev_trace])
    rw [rev_trace]
    exact hd
  have op (x) (hx : x ∈ S) : S ∈ 𝓝[B] x := by
    rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · rcases ht.1.eq_or_lt with h|h
      · rwa [← h]
      rcases ht.2.eq_or_lt with k|k
      · rwa [k,e]
      exact mem_of_superset (a.inside atlas ⟨h,k⟩) subset_union_left
    · rcases ht.1.eq_or_lt with h|h
      · rwa [← h]
      rcases ht.2.eq_or_lt with k|k
      · rwa [k,← e']
      exact mem_of_superset (b.inside atlas ⟨h,k⟩) subset_union_right
  refine Subset.antisymm (union_subset a.sub b.sub) ?_
  intro x hx
  by_contra hn
  obtain ⟨y,_,hy,hy'⟩ := isPreconnected_closed_iff.mp hc.2 S (closure (B \ S))
    (a.compact.union b.compact).isClosed isClosed_closure
    (fun z hz => or_iff_not_imp_left.mpr fun h => subset_closure ⟨hz,h⟩)
    ⟨_,a.sub a.start,Or.inl a.start⟩ ⟨_,hx,subset_closure ⟨hx,hn⟩⟩
  obtain ⟨u,hu,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (op y hy)
  obtain ⟨z,hz,hz',hz''⟩ := mem_closure_iff_nhds.mp hy' u hu
  exact hz'' (hs ⟨hz,hz'⟩)

set_option maxHeartbeats 800000 in
private lemma circuit (hc : IsCompact B) (hn : IsConnected B)
    (hl : ∀ x ∈ B, ∃ a : Arc B, ∃ t ∈ Ioo 0 a.r,
      a.f t = x ∧ a.trace ∈ 𝓝[B] x) :
    ∃ (L : ℝ) (f : ℝ → X), 0 < L ∧ ContinuousOn f (Icc 0 L) ∧
      f 0 = f L ∧ f '' Icc 0 L = B ∧
      ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x < y → f x = f y → x = 0 ∧ y = L := by
  have atlas : Atlas B := by
    intro x hx
    obtain ⟨a,t,ht,rfl,hs⟩ := hl x hx
    obtain ⟨b,c,hb,hc,hd,h,_,_⟩ := a.splitAt ht hs
    exact ⟨b,c,hb,hc,hd,h⟩
  choose p u hu he hm using hl
  obtain ⟨s,hs⟩ := hc.elim_nhdsWithin_subcover' (fun x hx => (p x hx).f '' Ioo 0 (p x hx).r)
    (by
      intro x hx
      let d := p x hx
      have ht : x ≠ d.f 0 := by
        rw [← he x hx]
        exact fun h => (hu x hx).1.ne' (d.inj (Ioo_subset_Icc_self (hu x hx)) ⟨le_rfl,d.pos.le⟩ h)
      have hr : x ≠ d.f d.r := by
        rw [← he x hx]
        exact fun h => (hu x hx).2.ne (d.inj (Ioo_subset_Icc_self (hu x hx)) ⟨d.pos.le,le_rfl⟩ h)
      filter_upwards [hm x hx,mem_nhdsWithin_of_mem_nhds (isOpen_ne_fun continuous_id
        (continuous_const (y := d.f 0)) |>.mem_nhds ht),
        mem_nhdsWithin_of_mem_nhds (isOpen_ne_fun continuous_id
        (continuous_const (y := d.f d.r)) |>.mem_nhds hr)] with z hz h1 h2
      obtain ⟨v,hv,rfl⟩ := hz
      exact ⟨v,⟨hv.1.lt_of_ne (fun e => h1 (congrArg d.f e.symm)),
        hv.2.lt_of_ne (fun e => h2 (congrArg d.f e))⟩,rfl⟩)
  let marks := ⋃ x ∈ (s : Set B), {(p x x.property).f 0,(p x x.property).f (p x x.property).r}
  have finite : marks.Finite := s.finite_toSet.biUnion fun _ _ => by simp
  have hfin : (range fun d : Arc B => d.trace ∩ marks).Finite :=
    finite.finite_subsets.subset (by rintro _ ⟨d,rfl⟩; exact inter_subset_right)
  obtain ⟨x,hx⟩ := hn.1
  obtain ⟨_,⟨a,rfl⟩,hmax⟩ := hfin.exists_maximal ⟨_,p x hx,rfl⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (a.sub a.last))
  obtain ⟨hz,t,ht,et⟩ := mem_iUnion.mp hz
  let d := p z z.property
  obtain ⟨b,c,hb,hc',hdis,hs',eb,ec⟩ := d.splitAt ht (d.inside atlas ht)
  have ex (k : Arc B) (ek : k.f k.r ∈ marks) (e : a.rev.f 0 = k.f 0)
      (esc : ∃ t ∈ Ioc 0 k.r, ∀ u ∈ Ioc 0 t, k.f u ∉ a.rev.trace) :
      ∃ b : Arc B, a.f a.r = b.f 0 ∧ a.f 0 = b.f b.r ∧
        ∀ t ∈ Ioo 0 b.r, b.f t ∉ a.trace := by
    rw [rev_trace] at esc
    obtain ⟨δ,hδ,he'⟩ := esc
    apply a.returnArc atlas k (by simpa [rev] using e) δ hδ he'
    intro l sub h
    exact h.2 (hmax (show l.trace ∩ marks ∈ range (fun d : Arc B => d.trace ∩ marks)
      from ⟨l,rfl⟩) (inter_subset_inter sub (Subset.refl _)) (show k.f k.r ∈ l.trace ∩ marks
        from ⟨h.1,ek⟩) |>.1)
  have er : a.rev.f 0 = d.f t := by simp [rev,d,et]
  have back : ∃ b : Arc B, a.f a.r = b.f 0 ∧ a.f 0 = b.f b.r ∧
        ∀ t ∈ Ioo 0 b.r, b.f t ∉ a.trace := by
    rcases a.rev.aside b c (er.trans hb) (er.trans hc') hdis
      (by rw [er]; exact hs') with h|h
    · exact ex c (by rw [ec]; exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,by simp [d]⟩⟩) (er.trans hc')
        (a.rev.escape b c (er.trans hb) (er.trans hc') hdis h)
    · exact ex b (by rw [eb]; exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,by simp [d]⟩⟩) (er.trans hb)
        (a.rev.escape c b (er.trans hc') (er.trans hb) hdis.symm h)
  obtain ⟨q,hq,hq',haway⟩ := back
  obtain ⟨f,hf,l,r,heq⟩ := a.join q hq
  have ha := a.pos
  have hp := q.pos
  refine ⟨a.r+q.r,f,add_pos ha hp,hf,?_,heq.trans (a.closedCycle atlas hn q hq hq' haway),?_⟩
  · rw [l _ ⟨le_rfl,ha.le⟩, r _ ⟨by linarith,le_rfl⟩,add_sub_cancel_left,hq']
  intro x hx y hy hxy eq
  rcases le_or_gt y a.r with k|k
  · rw [l _ ⟨hx.1,hxy.le.trans k⟩,l _ ⟨hy.1,k⟩] at eq
    exact (hxy.ne (a.inj ⟨hx.1,hxy.le.trans k⟩ ⟨hy.1,k⟩ eq)).elim
  rw [r _ ⟨k.le,hy.2⟩] at eq
  rcases le_total x a.r with i|i
  · rw [l _ ⟨hx.1,i⟩] at eq
    have ey : y = a.r+q.r := hy.2.eq_or_lt.resolve_right fun lt =>
      haway (y-a.r) ⟨sub_pos.mpr k,by linarith⟩ ⟨x,⟨hx.1,i⟩,eq⟩
    rw [ey,add_sub_cancel_left,← hq'] at eq
    exact ⟨a.inj ⟨hx.1,i⟩ ⟨le_rfl,ha.le⟩ eq,ey⟩
  · rw [r _ ⟨i,hx.2⟩] at eq
    exact (hxy.ne (sub_left_injective (q.inj ⟨sub_nonneg.mpr i,by linarith [hx.2]⟩
      ⟨sub_nonneg.mpr k.le,by linarith [hy.2]⟩ eq))).elim

end Arc
end Arcs


set_option maxHeartbeats 800000 in
private lemma edgeArc (x) (hx : x ∈ boundary M) :
    ∃ a : Arc (boundary M), ∃ t ∈ Ioo 0 a.r,
      a.f t = x ∧ a.trace ∈ 𝓝[boundary M] x ∧ μH[1] a.trace ≠ ⊤ := by
  obtain ⟨W,φ,h,u,hu,h0,rfl⟩ := hx
  let p := fun t : ℝ => t • (EuclideanSpace.single 0 1 : Plane)
  have hp : ContDiff ℝ ∞ p := contDiff_id.smul contDiff_const
  have pu : p (u 0) = u := by
    ext i
    fin_cases i <;> simp [p,h0]
  have hw : p ⁻¹' W ∈ 𝓝 (u 0) := hp.continuous.continuousAt.preimage_mem_nhds
    (h.1.mem_nhds (by rwa [pu]))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hw
  let v := fun t : ℝ => p (u 0 + (t-δ/2))
  let I := Icc 0 δ
  have vin : MapsTo v I (W ∩ upperHalf) := by
    intro t ht
    constructor
    · apply hsub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    · change 0 ≤ v t 1
      simp [v,p]
  have dv : ContDiff ℝ ∞ v :=
    hp.comp (contDiff_const.add (contDiff_id.sub contDiff_const))
  have df : ContDiffOn ℝ ∞ (φ ∘ v) I :=
    h.2.1.comp dv.contDiffOn (fun t ht => (vin ht).1)
  have inj : InjOn (φ ∘ v) I := by
    intro s hs t ht e
    have eq := congrArg (fun w : Plane => w 0) (h.2.2.2.1 (vin hs) (vin ht) e)
    simp [v,p] at eq
    exact eq
  have into : MapsTo (φ ∘ v) I (boundary M) := by
    intro t ht
    exact ⟨W,φ,h,v t,(vin ht).1,by simp [v,p],rfl⟩
  let a : Arc (boundary M) := ⟨φ ∘ v,δ,hδ,df.continuousOn,inj,into⟩
  refine ⟨a,δ/2,⟨half_pos hδ, half_lt_self hδ⟩,by simp [a,v,pu],?_,?_⟩
  · have sub : boundary M ⊆ M := by
      rintro _ ⟨V,ψ,hψ,w,hw,he,rfl⟩
      obtain ⟨U, -, heq⟩ := hψ.2.2.2.2.2
      exact (show ψ w ∈ M ∩ U by rw [← heq]; exact ⟨w,⟨hw,he.ge⟩,rfl⟩).1
    have mem : {w : Plane | w 0 - u 0 + δ/2 ∈ I} ∈ 𝓝 u := by
      have hc : Continuous (fun w : Plane => w 0 - u 0 + δ/2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).add
          continuous_const
      exact hc.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by dsimp; linarith)
        (by dsimp; linarith))
    filter_upwards [nhdsWithin_mono (φ u) sub (chartNear h ⟨hu,h0.ge⟩ mem),
      self_mem_nhdsWithin] with y hy hb
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hy
    have hz : w 1 = 0 := le_antisymm (le_of_not_gt (fun hh =>
      interior_avoids h hw.1 hh hb)) hw.2
    refine ⟨w 0 - u 0 + δ/2,hw',congrArg φ ?_⟩
    change v _ = w
    ext i
    fin_cases i <;> simp [v,p,hz]
  · obtain ⟨K,hK⟩ := df.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
    apply ne_top_of_le_ne_top _ (hK.hausdorffMeasure_image_le (d := 1) zero_le_one)
    rw [hausdorffMeasure_real,ENNReal.rpow_one]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_Icc_lt_top.ne)

private lemma edgeFinite (hc : IsCompact (boundary M)) : μH[1] (boundary M) ≠ ⊤ := by
  apply hc.induction_on (p := fun s => μH[1] s ≠ ⊤)
  · simp
  · exact fun _ _ h ht => ne_top_of_le_ne_top ht (measure_mono h)
  · exact fun _ _ h k => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,k⟩)
      (measure_union_le _ _)
  · intro x hx
    obtain ⟨a,_,_,_,hn,h⟩ := edgeArc x hx
    exact ⟨_,hn,h⟩

/-! Length estimates. Projecting onto the distance from an endpoint gives a
lower bound for the Hausdorff measure of any connected set. Conversely any
curve factors through its accumulated variation by a nonexpanding map. -/

section Length
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma chord {s : Set X} (hs : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ENNReal.ofReal (dist x y) ≤ μH[1] s := by
  have hl : LipschitzWith 1 (fun z => dist z y) := LipschitzWith.of_dist_le_mul
    (fun a b => by simpa using dist_dist_dist_le_left a b y)
  have h := (measure_mono (μ := μH[1]) (hs.intermediate_value hy hx
    (show ContinuousOn (fun z => dist z y) s from hl.continuous.continuousOn))).trans
    (hl.hausdorffMeasure_image_le (d := 1) zero_le_one s)
  simpa [hausdorffMeasure_real,Real.volume_Icc] using h

omit [MeasurableSpace X] [BorelSpace X] in
private lemma through_length {f : ℝ → X} {s : Set ℝ} {p : ℝ → ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (f x) (f y) ≤ p y - p x) :
    ∃ g : ℝ → X, (∀ x ∈ s, g (p x) = f x) ∧ LipschitzOnWith 1 g (p '' s) := by
  let g := f ∘ Function.invFunOn p s
  have he (x) (hx : x ∈ s) : g (p x) = f x := by
    obtain ⟨hu,hv⟩ := Function.invFunOn_pos (f := p) (s := s) (b := p x) ⟨x,hx,rfl⟩
    change f (Function.invFunOn p s (p x)) = f x
    apply dist_le_zero.mp
    rcases le_total (Function.invFunOn p s (p x)) x with l|l
    · exact (h _ hu x hx l).trans (by rw [hv,sub_self])
    rw [dist_comm]
    exact (h x hx _ hu l).trans (by rw [hv,sub_self])
  refine ⟨g,he,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [he x hx, he y hy, NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm]
    exact (h x hx y hy hxy).trans (le_abs_self _)
  rw [dist_comm]
  exact (h y hy x hx hyx).trans (le_abs_self _)

private lemma image_le_var (f : ℝ → X) :
    μH[1] (f '' Icc (0:ℝ) 1) ≤ eVariationOn f (Icc 0 1) := by
  by_cases ht : eVariationOn f (Icc 0 1) = ⊤
  · rw [ht]; exact le_top
  let p := fun t : ℝ => (eVariationOn f (Icc 0 t)).toReal
  have hf (t : ℝ) (h : t ≤ 1) : eVariationOn f (Icc 0 t) ≠ ⊤ :=
    ne_top_of_le_ne_top ht (eVariationOn.mono f (Icc_subset_Icc_right h))
  have h (x) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ p y - p x := by
    have eq : eVariationOn f (Icc 0 x) + eVariationOn f (Icc x y) = eVariationOn f (Icc 0 y) := by
      simpa using eVariationOn.Icc_add_Icc f hx.1 hxy (mem_univ x)
    have hn := ne_top_of_le_ne_top ht
      (eVariationOn.mono f (Icc_subset_Icc hx.1 hy.2))
    have hle := ENNReal.toReal_mono hn (eVariationOn.edist_le f
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy))
    rw [← dist_edist] at hle
    unfold p
    rw [← eq,ENNReal.toReal_add (hf _ hx.2) hn]
    linarith
  obtain ⟨g,he,hl⟩ := through_length h
  have sub : p '' Icc 0 1 ⊆ Icc 0 (p 1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ht
      (eVariationOn.mono f (Icc_subset_Icc_right hx.2))⟩
  have heq : f '' Icc 0 1 = g '' (p '' Icc 0 1) := by
    rw [image_image]; exact image_congr (fun x hx => (he x hx).symm)
  rw [heq]
  refine (hl.hausdorffMeasure_image_le (d := 1) zero_le_one).trans ?_
  rw [ENNReal.coe_one,ENNReal.rpow_one,one_mul]
  refine (measure_mono sub).trans ?_
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,ENNReal.ofReal_toReal ht]


private structure CircleParam (B : Set X) where
  g : ℝ → X
  L : ℝ
  pos : 0 < L
  len : μH[1] B = ENNReal.ofReal L
  lip : LipschitzOnWith 1 g (Icc 0 L)
  full : g '' Icc 0 L = B
  seam : g 0 = g L
  simple : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x < y → g x = g y → x = 0 ∧ y = L

set_option maxHeartbeats 800000 in
private lemma param {B : Set X} (hB : μH[1] B ≠ ⊤) {r : ℝ} {f : ℝ → X} (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 r)) (he : f 0 = f r) (hs : f '' Icc 0 r = B)
    (hi : ∀ x ∈ Icc 0 r, ∀ y ∈ Icc 0 r, x < y → f x = f y → x = 0 ∧ y = r) :
    Nonempty (CircleParam B) := by
  have : NullSingletonClass (μH[1] : Measure X) := Measure.nullSingletonClass_hausdorff X one_pos
  let p := fun x : ℝ => (μH[1] (f '' Icc 0 x)).toReal
  have h0 : p 0 = 0 := by simp [p]
  have hz : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have hend : r ∈ Icc 0 r := ⟨hr.le,le_rfl⟩
  have fin {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ r) : μH[1] (f '' Icc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (measure_mono ((image_mono (Icc_subset_Icc hx hy)).trans hs.le))
  have diff (x) (hx : x ∈ Icc 0 r) (y) (hy : y ∈ Icc 0 r) (h : x ≤ y) :
      p y - p x = (μH[1] (f '' Icc x y)).toReal := by
    have hnull : μH[1] (f '' Icc 0 x ∩ f '' Icc x y) = 0 := by
      refine measure_mono_null (t := {f x, f 0}) ?_ ((finite_singleton (f 0)).insert (f x) |>.measure_zero _)
      rintro _ ⟨⟨u,hu,rfl⟩,v,hv,hv'⟩
      rcases (hu.2.trans hv.1).eq_or_lt with eq|hlt
      · left; exact congrArg f (le_antisymm hu.2 (eq.symm ▸ hv.1))
      · right
        exact congrArg f (hi u ⟨hu.1,hu.2.trans hx.2⟩ v
          ⟨hx.1.trans hv.1,hv.2.trans hy.2⟩ hlt hv'.symm).1
    have eq := measure_union_add_inter (μ := μH[1]) (f '' Icc 0 x)
      (isCompact_Icc.image_of_continuousOn (hf.mono (Icc_subset_Icc hx.1 hy.2))).measurableSet
    rw [hnull,add_zero,← image_union,Icc_union_Icc_eq_Icc hx.1 h] at eq
    unfold p
    rw [eq, ENNReal.toReal_add (fin le_rfl hx.2) (fin hx.1 hy.2),add_sub_cancel_left]
  have metric (x) (hx : x ∈ Icc 0 r) (y) (hy : y ∈ Icc 0 r) (h : x ≤ y) :
      dist (f x) (f y) ≤ p y - p x := by
    rw [diff x hx y hy h]
    exact (ENNReal.ofReal_le_iff_le_toReal (fin hx.1 hy.2)).mp
      (chord (isPreconnected_Icc.image f (hf.mono (Icc_subset_Icc hx.1 hy.2)))
        ⟨x,left_mem_Icc.mpr h,rfl⟩ ⟨y,right_mem_Icc.mpr h,rfl⟩)
  have mono : MonotoneOn p (Icc 0 r) :=
    fun x hx y hy h => sub_nonneg.mp (dist_nonneg.trans (metric x hx y hy h))
  have hp : 0 < p r := by
    have hm : r/2 ∈ Icc 0 r := ⟨(half_pos hr).le,(half_lt_self hr).le⟩
    have ne : f 0 ≠ f (r/2) := fun e =>
      (half_lt_self hr).ne (hi _ hz _ hm (half_pos hr) e).2
    linarith [dist_pos.mpr ne,metric _ hz _ hm (half_pos hr).le,mono hm hend hm.2]
  have cp : ContinuousOn p (Icc 0 r) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let μ : Measure X := (μH[1]).restrict B
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB
    obtain ⟨U,hU,ho,hm⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {f x} (ENNReal.ofReal ε)
      (by rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ,hδ,hsu⟩ := Metric.mem_nhdsWithin_iff.mp
      (hf x hx (ho.mem_nhds (hU (mem_singleton _))))
    have small (u) (hu : u ∈ Icc 0 r) (v) (hv : v ∈ Icc 0 r) (huv : u ≤ v)
        (du : dist u x < δ) (dv : dist v x < δ) : p v - p u < ε := by
      rw [diff u hu v hv huv]
      apply ENNReal.toReal_lt_of_lt_ofReal
      apply lt_of_le_of_lt _ hm
      rw [show μ = (μH[1]).restrict B from rfl,Measure.restrict_apply ho.measurableSet]
      apply measure_mono
      rintro _ ⟨z,hz,rfl⟩
      have iz := Icc_subset_Icc hu.1 hv.2 hz
      rw [Real.dist_eq,abs_lt] at du dv
      exact ⟨hsu ⟨by rw [Metric.mem_ball,Real.dist_eq,abs_lt]
                     constructor <;> linarith [du.1,dv.2,hz.1,hz.2], iz⟩,hs ▸ mem_image_of_mem f iz⟩
    refine ⟨δ,hδ,?_⟩
    intro y hy dy
    rw [Real.dist_eq]
    rcases le_total x y with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono hx hy l))]
      exact small x hx y hy l (by simpa) dy
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (mono hy hx l))]
    exact small y hy x hx l dy (by simpa)
  obtain ⟨g,eg,gl⟩ := through_length metric
  have hpi : p '' Icc 0 r = Icc 0 (p r) := by
    refine Subset.antisymm ?_ (by simpa [h0] using intermediate_value_Icc hr.le cp)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨h0 ▸ mono hz hx hx.1, mono hx hend hx.2⟩
  have hfull : g '' Icc 0 (p r) = B := by
    rw [← hpi,image_image,← hs]
    exact image_congr (fun x hx => eg x hx)
  refine ⟨⟨g,p r,hp,by unfold p; rw [hs,ENNReal.ofReal_toReal hB],hpi ▸ gl,hfull,
    by rw [← h0, eg _ hz, eg _ hend,he],?_⟩⟩
  rw [← hpi]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ lt eq
  rw [eg _ hx,eg _ hy] at eq
  obtain ⟨ex,ey⟩ := hi x hx y hy (lt_of_not_ge fun h => lt.not_ge (mono hy hx h)) eq
  rw [ex,ey,h0]; exact ⟨rfl,rfl⟩

end Length

section Separation
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {B : Set X}
namespace CircleParam
variable (c : CircleParam B)

private lemma image_sub {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ c.L) :
    c.g '' Icc u v ⊆ B := (image_mono (Icc_subset_Icc hu hv)).trans c.full.le

private lemma compact {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ c.L) :
    IsCompact (c.g '' Icc u v) :=
  isCompact_Icc.image_of_continuousOn (c.lip.continuousOn.mono (Icc_subset_Icc hu hv))

private lemma arc_le {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ c.L) :
    μH[1] (c.g '' Icc u v) ≤ ENNReal.ofReal (v-u) := by
  have h := (c.lip.mono (Icc_subset_Icc hu hv)).hausdorffMeasure_image_le (d := 1) zero_le_one
  simpa [hausdorffMeasure_real, Real.volume_Icc] using h

/-- Two omitted points separate the two intervening arcs. -/
private lemma split {C : Set X} (hs : C ⊆ B) (hc : IsPreconnected C)
    {u v : ℝ} (hu : u ∈ Icc 0 c.L) (hv : v ∈ Icc 0 c.L) (h : u ≤ v)
    (nu : c.g u ∉ C) (nv : c.g v ∉ C) {x y : ℝ}
    (hx : x ∈ Icc u v) (hy : y ∈ Icc 0 u ∪ Icc v c.L)
    (cx : c.g x ∈ C) (cy : c.g y ∈ C) : False := by
  have he : C ⊆ c.g '' Icc u v ∪ (c.g '' Icc 0 u ∪ c.g '' Icc v c.L) := by
    rw [← image_union,← image_union,union_left_comm, Icc_union_Icc_eq_Icc h hv.2,
      Icc_union_Icc_eq_Icc hu.1 hu.2,c.full]
    exact hs
  obtain ⟨z,hz,⟨t,ht,et⟩,h'⟩ := isPreconnected_closed_iff.mp hc _ _
    (c.compact hu.1 hv.2).isClosed
    ((c.compact le_rfl hu.2).union (c.compact hv.1 le_rfl)).isClosed he
    ⟨_,cx,x,hx,rfl⟩ ⟨_,cy,by rw [← image_union]; exact ⟨y,hy,rfl⟩⟩
  have it := Icc_subset_Icc hu.1 hv.2 ht
  have nt : u < t := ht.1.lt_of_ne (by rintro rfl; exact nu (et.symm ▸ hz))
  have mt : t < v := ht.2.lt_of_ne (by rintro rfl; exact nv (et.symm ▸ hz))
  rcases h' with ⟨a,ha,ea⟩|⟨a,ha,ea⟩
  · exact (mt.trans_le hv.2).ne (c.simple a ⟨ha.1,ha.2.trans hu.2⟩ t it
      (ha.2.trans_lt nt) (ea.trans et.symm)).2
  · exact (hu.1.trans_lt nt).ne' (c.simple t it a ⟨hv.1.trans ha.1,ha.2⟩
      (mt.trans_le ha.1) (et.trans ea.symm)).1

set_option maxHeartbeats 800000 in
private lemma lower {C : Set X} (hs : C ⊆ B) (hc : IsPreconnected C)
    {x y : ℝ} (hx : x ∈ Icc 0 c.L) (hy : y ∈ Icc 0 c.L) (hxy : x ≤ y)
    (cx : c.g x ∈ C) (cy : c.g y ∈ C) :
    ENNReal.ofReal (min (y-x) (c.L-(y-x))) ≤ μH[1] C := by
  have front := c.arc_le hx.1 hy.2
  have back : μH[1] (c.g '' Icc 0 x ∪ c.g '' Icc y c.L) ≤ ENNReal.ofReal (c.L-(y-x)) := by
    refine (measure_union_le _ _).trans ((add_le_add (c.arc_le le_rfl hx.2)
      (c.arc_le hy.1 le_rfl)).trans ?_)
    rw [sub_zero, ← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hy.2)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have tot : μH[1] B ≤ μH[1] (c.g '' Icc x y) + μH[1] (c.g '' Icc 0 x ∪ c.g '' Icc y c.L) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rw [← image_union,← image_union,union_left_comm, Icc_union_Icc_eq_Icc hxy hy.2,
      Icc_union_Icc_eq_Icc hx.1 hx.2,c.full]
  have eq : μH[1] B = ENNReal.ofReal (y-x) + ENNReal.ofReal (c.L-(y-x)) := by
    rw [c.len,← ENNReal.ofReal_add (sub_nonneg.mpr hxy) (by linarith [hx.1,hy.2])]
    congr 1; ring
  rw [eq] at tot
  rw [ENNReal.ofReal_min]
  by_cases h : c.g '' Icc x y ⊆ C
  · exact min_le_of_left_le ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (tot.trans (add_le_add (measure_mono h) back)))
  have he : c.g '' Icc 0 x ∪ c.g '' Icc y c.L ⊆ C := by
    obtain ⟨_,⟨u,hu,rfl⟩,nu⟩ := not_subset.mp h
    have iu : u ∈ Icc 0 c.L := Icc_subset_Icc hx.1 hy.2 hu
    rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · by_contra nv
      exact c.split hs hc ⟨hv.1,hv.2.trans hx.2⟩ iu (hv.2.trans hu.1) nv nu
        ⟨hv.2,hu.1⟩ (Or.inr ⟨hu.2,hy.2⟩) cx cy
    · by_contra nv
      exact c.split hs hc iu ⟨hy.1.trans hv.1,hv.2⟩ (hu.2.trans hv.1) nu nv
        ⟨hu.2,hv.1⟩ (Or.inl ⟨hx.1,hu.1⟩) cy cx
  exact min_le_of_right_le ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (tot.trans (add_le_add front (measure_mono he))))

end CircleParam
end Separation


/-! Compute the intrinsic distance in the given ambient-space definition. -/

private lemma pathBound {B : Set (EuclideanSpace ℝ (Fin N))} {a b x y : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (h : LipschitzOnWith 1 f (Icc a b))
    (hs : MapsTo f (Icc a b) B) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    intrinsicDist B (f x) (f y) ≤ ENNReal.ofReal |y-x| := by
  let p := fun t : ℝ => (1-t)*x+t*y
  have hp : MapsTo p (Icc 0 1) (Icc a b) := by
    intro t ht
    exact convex_Icc a b hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let K : NNReal := ⟨|y-x|, abs_nonneg _⟩
  have hl : LipschitzOnWith K (f ∘ p) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have h' := h.dist_le_mul _ (hp hs) _ (hp ht)
    rw [NNReal.coe_one,one_mul] at h'
    refine h'.trans ?_
    rw [Real.dist_eq,Real.dist_eq,show p s - p t = (y-x)*(s-t) by unfold p; ring,abs_mul]
    exact le_rfl
  unfold intrinsicDist
  refine iInf_le_of_le (f ∘ p) (iInf_le_of_le hl.continuousOn
    (iInf_le_of_le (hs.comp hp) (iInf_le_of_le (by simp [p]) (iInf_le_of_le (by simp [p]) ?_))))
  have hv := hl.comp_eVariationOn_le (g := id) (s := Icc (0:ℝ) 1) (fun _ h => h)
  rw [eVariationOn_id_Icc,sub_zero,ENNReal.ofReal_one,mul_one,ENNReal.coe_nnreal_eq] at hv
  exact hv

namespace CircleParam
variable {B : Set (EuclideanSpace ℝ (Fin N))} (c : CircleParam B)

private def twice (x : ℝ) := if x ≤ c.L then c.g x else c.g (x-c.L)

private lemma twice_left {x : ℝ} (h : x ≤ c.L) : c.twice x = c.g x := if_pos h
private lemma twice_right {x : ℝ} (h : c.L ≤ x) : c.twice x = c.g (x-c.L) := by
  rcases h.eq_or_lt with e|lt
  · rw [← e,c.twice_left le_rfl,sub_self,c.seam]
  exact if_neg lt.not_ge

set_option maxHeartbeats 800000 in
private lemma twice_lip : LipschitzOnWith 1 c.twice (Icc 0 (c.L+c.L)) := by
  have aux (x) (hx : x ∈ Icc 0 (c.L+c.L)) (y) (hy : y ∈ Icc 0 (c.L+c.L))
      (le : x ≤ y) : dist (c.twice x) (c.twice y) ≤ dist x y := by
    rcases le_total y c.L with k|k
    · rw [c.twice_left (le.trans k),c.twice_left k]
      simpa using c.lip.dist_le_mul x ⟨hx.1,le.trans k⟩ y ⟨hy.1,k⟩
    rw [c.twice_right k]
    have iy : y-c.L ∈ Icc 0 c.L := ⟨sub_nonneg.mpr k,by linarith [hy.2]⟩
    rcases le_total c.L x with i|i
    · rw [c.twice_right i]
      simpa [Real.dist_eq] using c.lip.dist_le_mul _
        (show x-c.L ∈ Icc 0 c.L from ⟨sub_nonneg.mpr i,by linarith [hx.2]⟩) _ iy
    rw [c.twice_left i]
    have h1 := c.lip.dist_le_mul _ (show x ∈ Icc 0 c.L from ⟨hx.1,i⟩) _
      (show c.L ∈ Icc 0 c.L from ⟨c.pos.le,le_rfl⟩)
    have h2 := c.lip.dist_le_mul _ (show (0:ℝ) ∈ Icc 0 c.L from ⟨le_rfl,c.pos.le⟩) _ iy
    rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr i)] at h1
    rw [c.seam,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr iy.1)] at h2
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le)]
    exact (dist_triangle _ (c.g c.L) _).trans (by linarith)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [NNReal.coe_one,one_mul]
  rcases le_total x y with l|l
  · exact aux x hx y hy l
  rw [dist_comm,dist_comm x]
  exact aux y hy x hx l

private def gap (L x y : ℝ) := min |y-x| (L-|y-x|)

set_option maxHeartbeats 800000 in
private lemma distance {x y : ℝ} (hx : x ∈ Icc 0 c.L) (hy : y ∈ Icc 0 c.L) :
    intrinsicDist B (c.g x) (c.g y) = ENNReal.ofReal (gap c.L x y) := by
  have into : MapsTo c.g (Icc 0 c.L) B := mapsTo_iff_image_subset.mpr c.full.le
  have toB : MapsTo c.twice (Icc 0 (c.L+c.L)) B := by
    intro z hz
    rcases le_total z c.L with l|l
    · rw [c.twice_left l]; exact into ⟨hz.1,l⟩
    rw [c.twice_right l]; exact into ⟨sub_nonneg.mpr l,by linarith [hz.2]⟩
  apply le_antisymm
  · rw [gap, ENNReal.ofReal_min]
    refine le_min (pathBound c.lip into hx hy) ?_
    have hL := c.pos
    rcases le_total x y with l|l
    · have h := pathBound c.twice_lip toB
        (show x+c.L ∈ Icc 0 (c.L+c.L) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
        (show y ∈ Icc 0 (c.L+c.L) from ⟨hy.1,by linarith [hy.2]⟩)
      rw [c.twice_right (by linarith [hx.1] : c.L ≤ x+c.L),add_sub_cancel_right,
        c.twice_left hy.2,abs_of_nonpos (by linarith [hx.1,hy.2] : y-(x+c.L) ≤ 0)] at h
      rw [abs_of_nonneg (sub_nonneg.mpr l),show c.L-(y-x) = -(y-(x+c.L)) by ring]
      exact h
    · have h := pathBound c.twice_lip toB
        (show x ∈ Icc 0 (c.L+c.L) from ⟨hx.1,by linarith [hx.2]⟩)
        (show y+c.L ∈ Icc 0 (c.L+c.L) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
      rw [c.twice_left hx.2,c.twice_right (by linarith [hy.1] : c.L ≤ y+c.L),
        add_sub_cancel_right,abs_of_nonneg (by linarith [hy.1,hx.2] : 0 ≤ y+c.L-x)] at h
      rw [abs_of_nonpos (sub_nonpos.mpr l),show c.L- -(y-x) = y+c.L-x by ring]
      exact h
  · unfold intrinsicDist
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hs => le_iInf fun h0 =>
      le_iInf fun h1 => le_trans ?_ (image_le_var f)
    have hc := isPreconnected_Icc.image f hf
    have cx : c.g x ∈ f '' Icc (0:ℝ) 1 := ⟨0,⟨le_rfl,zero_le_one⟩,h0⟩
    have cy : c.g y ∈ f '' Icc (0:ℝ) 1 := ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩
    unfold gap
    rcases le_total x y with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact c.lower hs.image_subset hc hx hy l cx cy
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    exact c.lower hs.image_subset hc hy hx l cy cx

/-! The half-turn in arclength coordinates. -/

private def halfTurn (L x : ℝ) := if x ≤ L/2 then x+L/2 else x-L/2

private lemma turn_mem {L x : ℝ} (hx : x ∈ Icc 0 L) : halfTurn L x ∈ Icc 0 L := by
  simp only [halfTurn,mem_Icc] at *
  split <;> constructor <;> linarith

private lemma gap_self {L : ℝ} (h : 0 < L) (x : ℝ) : gap L x x = 0 := by
  simp [gap,h.le]

private lemma gap_nn {L x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) : 0 ≤ gap L x y := by
  exact le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩))

set_option maxHeartbeats 800000 in
private lemma gap_tri {L x y z : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hz : z ∈ Icc 0 L) :
    gap L x z ≤ gap L x y + gap L y z := by
  simp only [gap,mem_Icc,abs_eq_max_neg,min_def,max_def] at *
  grind

set_option maxHeartbeats 800000 in
private lemma gap_turn {L x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    gap L (halfTurn L x) (halfTurn L y) = gap L x y := by
  simp only [halfTurn,gap,mem_Icc,abs_eq_max_neg,min_def,max_def] at *
  grind

private lemma gap_half {L x : ℝ} (hx : x ∈ Icc 0 L) : gap L x (halfTurn L x) = L/2 := by
  simp only [halfTurn,gap,mem_Icc,abs_eq_max_neg,min_def,max_def] at *
  grind

private lemma turn_eq {x y : ℝ} (hx : x ∈ Icc 0 c.L) (hy : y ∈ Icc 0 c.L)
    (e : c.g x = c.g y) : c.g (halfTurn c.L x) = c.g (halfTurn c.L y) := by
  have h : halfTurn c.L 0 = halfTurn c.L c.L := by
    rw [halfTurn,halfTurn,if_pos (half_pos c.pos).le,if_neg (half_lt_self c.pos).not_ge]
    ring
  rcases lt_trichotomy x y with l|rfl|l
  · obtain ⟨rfl,rfl⟩ := c.simple _ hx _ hy l e
    rw [h]
  · rfl
  obtain ⟨rfl,rfl⟩ := c.simple _ hy _ hx l e.symm
  rw [h]

private lemma turn_twice {x : ℝ} (hx : x ∈ Icc 0 c.L) :
    c.g (halfTurn c.L (halfTurn c.L x)) = c.g x := by
  by_cases h : x = 0
  · rw [h,show halfTurn c.L (halfTurn c.L 0) = c.L by
      simp only [halfTurn,if_pos (half_pos c.pos).le,zero_add,le_refl,ite_true]; ring]
    exact c.seam.symm
  have hp := hx.1.lt_of_ne (Ne.symm h)
  congr 1
  unfold halfTurn
  split_ifs <;> linarith [hx.2]

private lemma turn_cont : ContinuousOn (fun t => c.g (halfTurn c.L t)) (Icc 0 c.L) := by
  have h : MapsTo (fun t => t+c.L/2) (Icc 0 c.L) (Icc 0 (c.L+c.L)) := by
    intro t ht
    exact ⟨by linarith [ht.1,c.pos],by linarith [ht.2,c.pos]⟩
  refine (c.twice_lip.continuousOn.comp (continuousOn_id.add continuousOn_const) h).congr ?_
  intro t _
  change c.g (halfTurn c.L t) = c.twice (t+c.L/2)
  unfold halfTurn
  split
  · rw [c.twice_left (by linarith)]
  · rw [c.twice_right (by linarith),show t+c.L/2-c.L = t-c.L/2 by ring]

set_option maxHeartbeats 800000 in
private lemma realize (c : CircleParam B) :
    let d := fun x y : B => intrinsicDist B x y
    (∀ x, d x x = 0) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      ∃ (A : B ≃ₜ B) (a : ℝ≥0∞), Function.Involutive A ∧
        (∀ x, A x ≠ x) ∧ (∀ x y, d (A x) (A y) = d x y) ∧
        (∀ x, d x (A x) = a) ∧ μH[1] B = 2 * a := by
  choose u hu eu using (show ∀ x : B, ∃ t ∈ Icc 0 c.L, c.g t = x.val from
    fun x => (show x.val ∈ c.g '' Icc 0 c.L by rw [c.full]; exact x.property))
  let q : ↥(Icc 0 c.L) → B := fun t => ⟨c.g t, c.image_sub le_rfl le_rfl ⟨_,t.property,rfl⟩⟩
  have hq : Continuous q := (continuousOn_iff_continuous_domRestrict.mp c.lip.continuousOn).subtype_mk _
  have sur : Function.Surjective q := fun x => ⟨⟨u x,hu x⟩,Subtype.ext (eu x)⟩
  let A : B → B := fun x => q ⟨halfTurn c.L (u x),turn_mem (hu x)⟩
  have act (t : ↥(Icc 0 c.L)) : (A (q t)).val = c.g (halfTurn c.L t.val) :=
    c.turn_eq (hu _) t.property (eu (q t))
  have inv : Function.Involutive A := fun x => Subtype.ext
    ((act ⟨_,turn_mem (hu x)⟩).trans ((c.turn_twice (hu x)).trans (eu x)))
  have ac : Continuous A := by
    apply (hq.isClosedMap.isQuotientMap hq sur).continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp c.turn_cont).congr (fun t => (act t).symm)
  let a : B ≃ₜ B := { toFun := A, invFun := A, left_inv := inv, right_inv := inv,
                       continuous_toFun := ac, continuous_invFun := ac }
  have hd (x y : B) : intrinsicDist B x.val y.val = ENNReal.ofReal (gap c.L (u x) (u y)) := by
    rw [← eu x,← eu y]
    exact c.distance (hu x) (hu y)
  have zero (x : B) : intrinsicDist B x.val x.val = 0 := by
    rw [hd,gap_self c.pos,ENNReal.ofReal_zero]
  have opp (x : B) : intrinsicDist B x.val (a x).val = ENNReal.ofReal (c.L/2) := by
    change intrinsicDist B x.val (c.g (halfTurn c.L (u x))) = _
    rw [← eu x,c.distance (hu x) (turn_mem (hu x)),gap_half (hu x)]
  refine ⟨zero,?_,a,ENNReal.ofReal (c.L/2),inv,?_,?_,opp,?_⟩
  · intro x y z
    change intrinsicDist B x.val z.val ≤ intrinsicDist B x.val y.val + intrinsicDist B y.val z.val
    rw [hd,hd,hd,← ENNReal.ofReal_add (gap_nn (hu x) (hu y)) (gap_nn (hu y) (hu z))]
    exact ENNReal.ofReal_le_ofReal (gap_tri (hu x) (hu y) (hu z))
  · intro x e
    have h := opp x
    rw [e,zero] at h
    exact (ENNReal.ofReal_pos.mpr (half_pos c.pos)).ne h
  · intro x y
    change intrinsicDist B (c.g (halfTurn c.L (u x))) (c.g (halfTurn c.L (u y))) =
      intrinsicDist B x.val y.val
    rw [c.distance (turn_mem (hu x)) (turn_mem (hu y)),gap_turn (hu x) (hu y),hd]
  · rw [c.len,two_mul,← ENNReal.ofReal_add (half_pos c.pos).le (half_pos c.pos).le,add_halves]

end CircleParam

end FillingCircle
end

open FillingCircle

theorem OMA.solution : OMA.R_wp_filling_area_conjecture_R2.H1 := by
  intro N M hc hs hn
  have hb := compact_edge hc hs
  obtain ⟨r,f,hr,hf,he,hfull,hi⟩ := Arc.circuit hb hn (by
    intro x hx
    obtain ⟨a,t,ht,e,h,_⟩ := edgeArc x hx
    exact ⟨a,t,ht,e,h⟩)
  obtain ⟨c⟩ := param (edgeFinite hb) hr hf he hfull hi
  exact c.realize
