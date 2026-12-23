import OMAReductions.R_wp_more_than_seven_faces_R1

-- Credit: @longvvy

/-!
# Local charts for disks glued along arcs

At a boundary point, two incident arcs already cover a neighborhood on the circle.
Consequently at most three disks meet. We use radial collars of matching arcs to
model a double point by two half-planes and a triple point by a half-plane and
two quadrants. The charts are built as compact graphs, so it suffices to check
the identifications on the edges of the sectors.
-/

noncomputable section

namespace DiskGluing

open Set Filter Topology Metric Function

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev D := ↥(closedBall (0 : E) 1)
abbrev S := ↥(sphere (0 : E) 1)
abbrev P := ℝ × ℝ

variable {X : Type} [TopologicalSpace X]

def Chart (x : X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Nonempty (V ≃ₜ E)

lemma quotientT2 {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (r : Setoid Y) (hr : IsClosed {p : Y × Y | r.r p.1 p.2}) : T2Space (Quotient r) := by
  let q : Y → Quotient r := Quotient.mk r
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have prop : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, ?_⟩
    · intro A hA
      rw [← hq.isClosed_preimage]
      convert isClosedMap_fst_of_compactSpace _
        (hr.inter (hA.preimage continuous_snd)) using 1
      ext a
      simp [q, Quotient.eq, Prod.exists, and_comm]
      exact exists_congr fun _ => and_congr_right fun _ => ⟨r.iseqv.symm, r.iseqv.symm⟩
    · intro x
      obtain ⟨y, rfl⟩ := hq.surjective x
      convert (hr.preimage (continuous_id.prodMk (continuous_const (y := y)))).isCompact using 1
      ext z
      simp [q, Quotient.eq]
  rw [t2_iff_isClosed_diagonal]
  have h := (prop.prodMap prop).isClosedMap.isQuotientMap
    (prop.prodMap prop).continuous (hq.surjective.prodMap hq.surjective)
  rw [← h.isClosed_preimage]
  simpa [q, diagonal, Quotient.eq] using hr

lemma chartOfEmb {Z L : Type} [TopologicalSpace Z] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {f : Z → L} {g : Z → X} (hf : IsEmbedding f) (hg : IsEmbedding g) (z : Z)
    (hn : range f ∈ 𝓝 (f z)) (hm : range g ∈ 𝓝 (g z)) (e : L ≃ₜ E) :
    Chart (g z) := by
  obtain ⟨U, ho, he⟩ := hf.isInducing.isOpen_iff.mp
    (IsOpen.preimage hg.continuous (t := interior (range g)) isOpen_interior)
  have hu : f z ∈ U := show z ∈ f ⁻¹' U by rw [he]; exact mem_interior_iff_mem_nhds.mpr hm
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hn (ho.mem_nhds hu))
  let B := ball (f z) r
  let A := f ⁻¹' B
  have hA : IsOpen A := isOpen_ball.preimage hf.continuous
  have hB : f '' A = B := image_preimage_eq_of_subset (fun _ h => (hs h).1)
  obtain ⟨W, hw, hwA⟩ := hg.isInducing.isOpen_iff.mp hA
  have hopen : g '' A = W ∩ interior (range g) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨show y ∈ g ⁻¹' W by rwa [hwA], ?_⟩
      have hy' : y ∈ f ⁻¹' U := (hs hy).2
      rw [he] at hy'
      exact hy'
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, rfl⟩ := interior_subset hx'
      exact ⟨y, hwA ▸ (show y ∈ g ⁻¹' W from hx), rfl⟩
  let b := OpenPartialHomeomorph.univBall (f z) r
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : b.target = B := OpenPartialHomeomorph.univBall_target _ hr
  refine ⟨g '' A, hopen.symm ▸ hw.inter isOpen_interior,
    ⟨z, mem_ball_self hr, rfl⟩, ⟨?_⟩⟩
  exact (hg.homeomorphImage A).symm.trans <| (hf.homeomorphImage A).trans <|
    (Homeomorph.setCongr (hB.trans bt.symm)).trans <| b.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr bs).trans <| (Homeomorph.Set.univ L).trans e

def Match (A B : Set (P × X)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a.1 = b.1 ↔ a.2 = b.2

omit [TopologicalSpace X] in
lemma Match.flip {A B : Set (P × X)} (h : Match A B) : Match B A := by
  intro b hb a ha
  rw [eq_comm, h a ha b hb, eq_comm]

omit [TopologicalSpace X] in
lemma Match.join {A B : Set (P × X)} (ha : Match A A) (hb : Match B B)
    (hab : Match A B) : Match (A ∪ B) (A ∪ B) := by
  rintro a (ha' | ha') b (hb' | hb')
  · exact ha _ ha' _ hb'
  · exact hab _ ha' _ hb'
  · exact hab.flip _ ha' _ hb'
  · exact hb _ ha' _ hb'

variable [T2Space X]

lemma graphChart (x : X) {G : Set (P × X)} (hc : IsCompact G) (hg : Match G G)
    (h0 : (0, x) ∈ G) (hp : Prod.fst '' G ∈ 𝓝 (0 : P)) (hx : Prod.snd '' G ∈ 𝓝 x) :
    Chart x := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hc
  let f : G → P := fun a => a.1.1
  let g : G → X := fun a => a.1.2
  have hf : IsEmbedding f :=
    ((continuous_subtype_val.fst).isClosedEmbedding (fun a b h =>
      Subtype.ext (Prod.ext h ((hg _ a.2 _ b.2).mp h)))).isEmbedding
  have hh : IsEmbedding g :=
    ((continuous_subtype_val.snd).isClosedEmbedding (fun a b h =>
      Subtype.ext (Prod.ext ((hg _ a.2 _ b.2).mpr h) h))).isEmbedding
  refine chartOfEmb hf hh ⟨(0, x), h0⟩ ?_ ?_
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm.toHomeomorph
  · exact mem_of_superset hp fun _ ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩
  · exact mem_of_superset hx fun _ ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩

abbrev I := Icc (-1 : ℝ) 1
abbrev J := Icc (0 : ℝ) 1

lemma inI : (0 : ℝ) ∈ I := by constructor <;> norm_num

lemma small {A : Set ℝ} (h : A ∈ 𝓝 (0 : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ Icc (-a) a ⊆ A := by
  obtain ⟨a, ha, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨a, ha, by simpa [Real.closedBall_eq_Icc] using hs⟩

def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph

lemma sphereChart (x : S) : ∃ e : OpenPartialHomeomorph S ℝ, x ∈ e.source := by
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) x
  exact ⟨e.trans lineEquiv.toOpenPartialHomeomorph, mem_chart_source _ x, mem_univ _⟩

lemma realArc {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (-a) a)) (hi : InjOn f (Icc (-a) a)) :
    f '' Icc (-a) a ∈ 𝓝 (f 0) := by
  have h : -a ≤ a := by linarith
  have hz : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  rcases hc.strictMonoOn_of_injOn_Icc' h hi with hm | hm
  · exact mem_of_superset (Icc_mem_nhds (hm (left_mem_Icc.mpr h) hz (by linarith))
      (hm hz (right_mem_Icc.mpr h) ha)) (intermediate_value_Icc h hc)
  · exact mem_of_superset (Icc_mem_nhds (hm hz (right_mem_Icc.mpr h) ha)
      (hm (left_mem_Icc.mpr h) hz (by linarith))) (intermediate_value_Icc' h hc)

lemma sphereArc {f : ℝ → S} (hc : ContinuousOn f I) (hi : InjOn f I) :
    f '' I ∈ 𝓝 (f 0) := by
  obtain ⟨e, he⟩ := sphereChart (f 0)
  have hi0 : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨a, ha, hs⟩ := small (inter_mem hi0
    ((hc.continuousAt hi0).preimage_mem_nhds (e.open_source.mem_nhds he)))
  have hsub : Icc (-a) a ⊆ I := fun _ h => (hs h).1
  have hm : MapsTo f (Icc (-a) a) e.source := fun _ h => (hs h).2
  have hn := realArc ha (e.continuousOn.comp (hc.mono hsub) hm)
    (e.injOn.comp (hi.mono hsub) hm)
  filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).preimage_mem_nhds hn]
    with y hy hy'
  obtain ⟨t, ht, ht'⟩ := hy'
  exact ⟨t, hsub ht, e.injOn (hm ht) hy ht'⟩

lemma smallArc (s : S) (U : Set S) (hu : U ∈ 𝓝 s) :
    ∃ f : ℝ → S, ContinuousOn f I ∧ InjOn f I ∧ f 0 = s ∧ MapsTo f I U := by
  obtain ⟨e, he⟩ := sphereChart s
  let g : ℝ → ℝ := fun t => t + e s
  have ht : g 0 ∈ e.target := by simpa [g] using e.map_source he
  have hz : e.symm (g 0) = s := by simp [g, e.left_inv he]
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨a, ha, hs⟩ := small (hg.continuousAt.preimage_mem_nhds
    (inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht).preimage_mem_nhds
      (show U ∈ 𝓝 (e.symm (g 0)) by rwa [hz]))))
  let p : ℝ → ℝ := fun t => g (a * t)
  have hp (t : ℝ) (h : t ∈ I) : p t ∈ e.target ∩ e.symm ⁻¹' U :=
    hs (show a * t ∈ Icc (-a) a from
      ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)
  refine ⟨e.symm ∘ p, e.symm.continuousOn.comp (show Continuous p by unfold p; fun_prop).continuousOn
    (fun t h => (hp t h).1), ?_, by simpa [p] using hz, fun t h => (hp t h).2⟩
  intro t h u k eq
  have h' : a * t + e s = a * u + e s := e.symm.injOn (hp t h).1 (hp u k).1 eq
  exact mul_left_cancel₀ ha.ne' (add_right_cancel h')

def rim (s : S) : D := ⟨s.1, sphere_subset_closedBall s.2⟩

lemma rimEmb : IsEmbedding rim := by
  have hc : Continuous rim := continuous_subtype_val.subtype_mk _
  exact (hc.isClosedEmbedding (fun _ _ h => Subtype.ext (congrArg (fun y : D => y.1) h))).isEmbedding

lemma normS (s : S) : ‖s.1‖ = 1 := by simp

lemma normD (d : D) : ‖d.1‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using d.2

abbrev Box := I ×ˢ J

lemma inJ : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩

def collar (b : ℝ → S) (p : P) : D :=
  if h : p.2 ∈ J then
    ⟨(1 - p.2 / 2) • (b p.1).1, by
      rw [mem_closedBall, dist_zero_right, norm_smul, normS, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  else rim (b p.1)

lemma collarVal (b : ℝ → S) {p : P} (h : p.2 ∈ J) :
    (collar b p).1 = (1 - p.2 / 2) • (b p.1).1 := by simp [collar, h]

lemma collarNorm (b : ℝ → S) {p : P} (h : p.2 ∈ J) :
    ‖(collar b p).1‖ = 1 - p.2 / 2 := by
  rw [collarVal b h, norm_smul, normS, mul_one, Real.norm_eq_abs, abs_of_nonneg]
  linarith [h.2]

lemma collarZero (b : ℝ → S) (t : ℝ) : collar b (t, 0) = rim (b t) := by
  apply Subtype.ext
  rw [collarVal b (show (t, (0 : ℝ)).2 ∈ J from inJ)]
  simp [rim]

lemma collarCont {b : ℝ → S} (hc : ContinuousOn b I) : ContinuousOn (collar b) Box := by
  apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
  have h : ContinuousOn (fun p : P => (b p.1).1) Box :=
    continuous_subtype_val.continuousOn.comp' (hc.comp' continuous_fst.continuousOn
      (fun _ hp => hp.1)) (mapsTo_univ _ _)
  exact ((show Continuous (fun p : P => 1 - p.2 / 2) by fun_prop).continuousOn.smul h).congr
    (fun _ hp => collarVal b hp.2)

lemma collarInj {b : ℝ → S} (hi : InjOn b I) : InjOn (collar b) Box := by
  rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨s, v⟩ ⟨hs, hv⟩ h
  have huv := congrArg (fun d : D => ‖d.1‖) h
  rw [collarNorm b hu, collarNorm b hv] at huv
  have : u = v := by dsimp at huv; linarith
  subst v
  have he := congrArg Subtype.val h
  rw [collarVal b hu, collarVal b hv] at he
  have hu' : 1 - u / 2 ≠ 0 := by linarith [show u ≤ 1 from hu.2]
  exact Prod.ext (hi ht hs (Subtype.ext (smul_right_injective _ hu' he))) rfl

open NormedSpace in
lemma collarNear {b : ℝ → S} (hc : ContinuousOn b I) (hi : InjOn b I) :
    collar b '' Box ∈ 𝓝 (rim (b 0)) := by
  have h := sphereArc hc hi
  rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨U, hu, hs⟩ := h
  let d := rim (b 0)
  have hn : ‖d.1‖ = 1 := normS _
  have hn' : ‖d.1‖ ≠ 0 := by rw [hn]; norm_num
  have hc' : ContinuousAt (fun y : D => normalize y.1) d :=
    (continuous_subtype_val.norm.continuousAt.inv₀ hn').smul continuous_subtype_val.continuousAt
  have ht : ∀ᶠ y : D in 𝓝 d, normalize y.1 ∈ U :=
    hc'.preimage_mem_nhds (by rw [normalize_eq_self_of_norm_eq_one hn]; exact hu)
  filter_upwards [ht, (continuous_subtype_val.norm.continuousAt (x := d)).eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < ‖d.1‖ by rw [hn]; norm_num))] with y hy hy'
  have hpos : (1 / 2 : ℝ) < ‖y.1‖ := hy'
  have hne : y.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  let s : S := ⟨normalize y.1, by simpa using norm_normalize hne⟩
  obtain ⟨t, hti, he⟩ := hs (show s ∈ Subtype.val ⁻¹' U from hy)
  have hu' : 2 * (1 - ‖y.1‖) ∈ J := ⟨by linarith [normD y], by linarith⟩
  refine ⟨(t, 2 * (1 - ‖y.1‖)), ⟨hti, hu'⟩, Subtype.ext ?_⟩
  rw [collarVal b hu']
  dsimp only
  rw [he, show 1 - 2 * (1 - ‖y.1‖) / 2 = ‖y.1‖ by ring]
  exact norm_smul_normalize _

/-! Work with the images of the disks in the quotient. -/

structure Faces (n : ℕ) (X : Type) [TopologicalSpace X] where
  f : Fin n → D → X
  emb : ∀ i, IsEmbedding (f i)
  cover : ∀ x, ∃ i, x ∈ range (f i)
  edge : ∀ i (d : D), ‖d.1‖ = 1 ↔ ∃ j, i ≠ j ∧ f i d ∈ range (f j)
  seam : ∀ i j, i ≠ j → Nonempty (↥{d : D | f i d ∈ range (f j)} ≃ₜ ↥J)
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∀ x ∈ range (f i), x ∈ range (f j) → x ∈ range (f k) →
    ∀ y ∈ range (f i), y ∈ range (f j) → y ∈ range (f k) → x = y

variable {n : ℕ} (F : Faces n X)

namespace Faces

abbrev face (i : Fin n) := range (F.f i)

def Near (i : Fin n) (x : X) (A : Set X) : Prop :=
  ∀ d, F.f i d = x → ∀ᶠ y in 𝓝 d, F.f i y ∈ A

omit [T2Space X] in
lemma Near.mono {F : Faces n X} {i : Fin n} {x : X} {A B : Set X}
    (h : F.Near i x A) (hs : A ⊆ B) : F.Near i x B :=
  fun d hd => (h d hd).mono fun _ hy => hs hy

lemma closed (i : Fin n) : IsClosed (F.face i) :=
  (isCompact_range (F.emb i).continuous).isClosed

lemma nearAll {x : X} {A : Set X} (h : ∀ i, x ∈ F.face i → F.Near i x A) :
    A ∈ 𝓝 x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F.face i → y ∈ A := by
    rw [eventually_all]
    intro i
    have hcl := (F.emb i).continuous.isClosedMap
    have hp : ∀ d ∈ F.f i ⁻¹' {x}, ∀ᶠ y in 𝓝 d, F.f i y ∈ A :=
      fun d hd => h i ⟨d, hd⟩ d hd
    filter_upwards [hcl.eventually_nhds_fiber x hp] with y hy
    rintro ⟨d, rfl⟩
    exact hy d rfl
  filter_upwards [hall] with y hy
  obtain ⟨i, hi⟩ := F.cover y
  exact hy i hi

lemma single {x : X} {i : Fin n} (hi : x ∈ F.face i)
    (h : ∀ j, x ∈ F.face j → j = i) : Chart x := by
  obtain ⟨d, rfl⟩ := hi
  have hn : ‖d.1‖ < 1 :=
    lt_of_le_of_ne (normD _) fun he => by
      obtain ⟨j, hj, hx⟩ := (F.edge _ _).mp he
      exact hj (h j hx).symm
  refine chartOfEmb IsEmbedding.subtypeVal (F.emb i) d ?_ (F.nearAll ?_) (Homeomorph.refl _)
  · exact mem_of_superset (isOpen_ball.mem_nhds
      (show d.1 ∈ ball (0 : E) 1 by simpa using hn))
      fun y hy => ⟨⟨y, ball_subset_closedBall hy⟩, rfl⟩
  · intro j hj
    rw [h j hj]
    exact fun _ _ => Eventually.of_forall fun y => ⟨y, rfl⟩

def border (i : Fin n) : S → X := F.f i ∘ rim

omit [T2Space X] in
lemma borderEmb (i : Fin n) : IsEmbedding (F.border i) := (F.emb i).comp rimEmb

omit [T2Space X] in
lemma onBorder {i j : Fin n} {x : X} (h : i ≠ j) (hi : x ∈ F.face i) (hj : x ∈ F.face j) :
    x ∈ range (F.border i) := by
  obtain ⟨d, rfl⟩ := hi
  have hn := (F.edge i d).mpr ⟨j, h, hj⟩
  exact ⟨⟨d.1, by simpa only [mem_sphere, dist_zero_right] using hn⟩, rfl⟩

omit [T2Space X] in
lemma other {i : Fin n} {s : S} : ∃ j, i ≠ j ∧ F.border i s ∈ F.face j :=
  (F.edge _ _).mp (normS s)

end Faces

structure Arc (a : ℝ → X) (x : X) : Prop where
  cont : ContinuousOn a I
  inj : InjOn a I
  zero : a 0 = x

structure Ray (a : ℝ → X) (x : X) : Prop where
  cont : ContinuousOn a J
  inj : InjOn a J
  zero : a 0 = x

namespace Faces

variable {i j k : Fin n} {x : X}

omit [T2Space X] in
lemma liftArc {a : ℝ → X} (ha : Arc a x) (hm : MapsTo a I (range (F.border i))) :
    ∃ b : ℝ → S, ContinuousOn b I ∧ InjOn b I ∧ ∀ t ∈ I, F.border i (b t) = a t := by
  let : Nonempty S := by obtain ⟨s, _⟩ := hm inI; exact ⟨s⟩
  let b := invFun (F.border i) ∘ a
  have he : EqOn (F.border i ∘ b) a I := fun _ ht => invFun_eq (hm ht)
  refine ⟨b, (F.borderEmb i).continuousOn_iff.mpr (ha.cont.congr he), ?_, fun _ ht => he ht⟩
  intro t ht u hu h
  exact ha.inj ht hu ((he ht).symm.trans ((congrArg (F.border i) h).trans (he hu)))

lemma pairArc (hij : i ≠ j) (hi : x ∈ F.face i) (hj : x ∈ F.face j)
    (only : ∀ k, x ∈ F.face k → k = i ∨ k = j) :
    ∃ a : ℝ → X, Arc a x ∧ MapsTo a I (F.face i ∩ F.face j) := by
  obtain ⟨s, hs⟩ := F.onBorder hij hi hj
  have hn : F.border i ⁻¹' F.face j ∈ 𝓝 s := by
    have he : ∀ᶠ y in 𝓝 s, ∀ k, F.border i y ∈ F.face k → k = i ∨ k = j := by
      rw [eventually_all]
      intro k
      by_cases h : x ∈ F.face k
      · exact Eventually.of_forall fun _ _ => only _ h
      · filter_upwards [(F.borderEmb i).continuous.continuousAt.preimage_mem_nhds
          ((F.closed k).isOpen_compl.mem_nhds (show F.border i s ∈ (F.face k)ᶜ by rwa [hs]))]
          with y hy
        exact fun h' => (hy h').elim
    filter_upwards [he] with y hy
    obtain ⟨k, hk, hyk⟩ := F.other (i := i) (s := y)
    exact (hy k hyk).resolve_left hk.symm ▸ hyk
  obtain ⟨b, hc, hb, hz, hm⟩ := smallArc s _ hn
  exact ⟨F.border i ∘ b, ⟨(F.borderEmb i).continuous.comp_continuousOn hc,
    (F.borderEmb i).injective.comp_injOn hb, by simp [hz, hs]⟩,
    fun t ht => ⟨⟨rim (b t), rfl⟩, hm ht⟩⟩

omit [T2Space X] in
lemma seamRay (hij : i ≠ j) (hi : x ∈ F.face i) (hj : x ∈ F.face j) :
    ∃ a : ℝ → X, Ray a x ∧ MapsTo a J (F.face i ∩ F.face j) := by
  obtain ⟨d, rfl⟩ := hi
  obtain ⟨e⟩ := F.seam i j hij
  let p := e ⟨d, hj⟩
  obtain ⟨q, hq⟩ : ∃ q : ↥J, p.1 ≠ q.1 := by
    by_cases h : p.1 = 0
    · exact ⟨⟨1, zero_le_one, le_rfl⟩, by simp [h]⟩
    · exact ⟨⟨0, inJ⟩, h⟩
  let g := AffineMap.lineMap (k := ℝ) p.1 q.1
  have hg : Continuous g := by unfold g; fun_prop
  have hm : MapsTo g J J := fun _ ht => (convex_Icc _ _).lineMap_mem p.2 q.2 ht
  let b : ℝ → ↥J := fun t => Set.projIcc 0 1 zero_le_one (g t)
  have hb (t : ℝ) (ht : t ∈ J) : (b t).1 = g t :=
    congrArg Subtype.val (Set.projIcc_of_mem _ (hm ht))
  have hb0 : b 0 = p := Subtype.ext ((hb 0 inJ).trans (by simp [g]))
  let u : ↥J → X := fun t => F.f i (e.symm t).1
  have hu : IsEmbedding u := (F.emb i).comp (IsEmbedding.subtypeVal.comp e.symm.isEmbedding)
  refine ⟨u ∘ b, ⟨hu.continuous.comp_continuousOn ?_, hu.injective.comp_injOn ?_,
    by simp [u, hb0, p]⟩, fun t _ => ⟨⟨_, rfl⟩, (e.symm (b t)).2⟩⟩
  · exact IsEmbedding.subtypeVal.continuousOn_iff.mpr (hg.continuousOn.congr (fun _ ht => hb _ ht))
  · intro t ht v hv he
    exact AffineMap.lineMap_injective ℝ hq
      ((hb _ ht).symm.trans ((congrArg Subtype.val he).trans (hb _ hv)))

omit [T2Space X] in
lemma threeOnly (hij : i ≠ j) (hik : i ≠ k)
    (hi : x ∈ F.face i) (hj : x ∈ F.face j) (hk : x ∈ F.face k)
    {a : ℝ → X} (ha : Arc a x) (hm : MapsTo a I (range (F.border i)))
    (hs : MapsTo a I (F.face j ∪ F.face k)) :
    ∀ l, x ∈ F.face l → l = i ∨ l = j ∨ l = k := by
  intro l hl
  by_contra! hn
  obtain ⟨b, hc, hb, he⟩ := F.liftArc ha hm
  have hz : F.border i (b 0) = x := (he 0 inI).trans ha.zero
  have h := sphereArc hc hb
  rw [(F.borderEmb i).isInducing.nhds_eq_comap, hz, Filter.mem_comap] at h
  obtain ⟨U, hu, hU⟩ := h
  obtain ⟨c, cr, cm⟩ := F.seamRay hn.1.symm hi hl
  have ht : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [← cr.zero]
    exact (cr.cont 0 inJ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
  obtain ⟨t, ht', htc⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1
    from Ioc_mem_nhdsGT zero_lt_one) (ht.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))).exists
  have htj : t ∈ J := ⟨ht'.1.le, ht'.2⟩
  obtain ⟨ti, tl⟩ := cm htj
  obtain ⟨s, hse⟩ := F.onBorder hn.1.symm ti tl
  obtain ⟨v, hv, hev⟩ := hU (show F.border i s ∈ U by rwa [hse])
  have eq : a v = c t := (he v hv).symm.trans ((congrArg (F.border i) hev).trans hse)
  have hor := hs hv
  rw [eq] at hor
  apply ht'.1.ne'
  apply cr.inj htj inJ
  rw [cr.zero]
  rcases hor with tj | tk
  · exact F.triple i j l hij hn.1.symm hn.2.1.symm _ ti tj tl _ hi hj hl
  · exact F.triple i k l hik hn.1.symm hn.2.2.symm _ ti tk tl _ hi hk hl

end Faces

/-! Each collar gives a compact piece of the graph. -/

def panel (p : P → P) (g : P → X) : Set (P × X) := (fun z => (p z, g z)) '' Box

omit [T2Space X] in
lemma panelCompact {p : P → P} {g : P → X} (hp : Continuous p) (hg : ContinuousOn g Box) :
    IsCompact (panel p g) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hp.continuousOn.prodMk hg)

omit [TopologicalSpace X] [T2Space X] in
lemma panelMatch {p : P → P} {g : P → X} (hp : Injective p) (hg : InjOn g Box) :
    Match (panel p g) (panel p g) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  exact ⟨fun h => congrArg g (hp h), fun h => congrArg p (hg hz hw h)⟩

structure Patch (i : Fin n) (x : X) (a : ℝ → X) (g : P → X) : Prop where
  cont : ContinuousOn g Box
  inj : InjOn g Box
  near : F.Near i x (g '' Box)
  edge : ∀ t ∈ I, g (t, 0) = a t
  inside : ∀ z ∈ Box, g z ∈ F.face i
  meet : ∀ j, i ≠ j → ∀ z ∈ Box, g z ∈ F.face j → z.2 = 0

namespace Faces

variable {i j : Fin n} {x : X} {a b : ℝ → X}

omit [T2Space X] in
lemma patch (ha : Arc a x) (hm : MapsTo a I (range (F.border i))) :
    ∃ g, Patch F i x a g := by
  obtain ⟨b, hc, hb, he⟩ := F.liftArc ha hm
  refine ⟨F.f i ∘ collar b, ⟨(F.emb i).continuous.comp_continuousOn (collarCont hc),
    (F.emb i).injective.comp_injOn (collarInj hb), ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    have hd' : d = rim (b 0) := (F.emb i).injective
      (hd.trans ((he 0 inI).trans ha.zero).symm)
    rw [hd']
    filter_upwards [collarNear hc hb] with y hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨p, hp, rfl⟩
  · intro t ht
    rw [comp_apply, collarZero]
    exact he t ht
  · exact fun z _ => ⟨collar b z, rfl⟩
  · intro j h z hz hmem
    have hn := (F.edge i (collar b z)).mpr ⟨j, h, hmem⟩
    rw [collarNorm b hz.2] at hn
    linarith

end Faces

namespace Patch

variable {F : Faces n X} {i j : Fin n} {x : X} {a b : ℝ → X} {g h : P → X}

omit [T2Space X] in
lemma nearPanel (u : Patch F i x a g) (p : P → P) {G : Set (P × X)}
    (hs : panel p g ⊆ G) : F.Near i x (Prod.snd '' G) := by
  apply u.near.mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(p z, g z), hs ⟨z, hz, rfl⟩, rfl⟩

omit [T2Space X] in
lemma matchPanels (u : Patch F i x a g) (v : Patch F j x b h) (hne : i ≠ j)
    {p q : P → P} {r : ℝ → ℝ → Prop}
    (geom : ∀ z ∈ Box, ∀ w ∈ Box, p z = q w ↔ z.2 = 0 ∧ w.2 = 0 ∧ r z.1 w.1)
    (rel : ∀ t ∈ I, ∀ s ∈ I, a t = b s ↔ r t s) :
    Match (panel p g) (panel q h) := by
  rintro _ ⟨⟨t, d⟩, hz, rfl⟩ _ ⟨⟨s, e⟩, hw, rfl⟩
  change p (t,d) = q (s,e) ↔ g (t,d) = h (s,e)
  rw [geom _ hz _ hw, ← rel _ hz.1 _ hw.1]
  constructor
  · rintro ⟨hd, he, ha⟩
    change d = 0 at hd
    change e = 0 at he
    rw [hd, he, u.edge t hz.1, v.edge s hw.1, ha]
  · intro he
    have hd : d = 0 := u.meet j hne _ hz (he.symm ▸ v.inside _ hw)
    have he' : e = 0 := v.meet i hne.symm _ hw (he ▸ u.inside _ hz)
    refine ⟨hd, he', ?_⟩
    rw [hd, he', u.edge t hz.1, v.edge s hw.1] at he
    exact he

end Patch

/-! A coordinate model for the two possible gluings. -/

def down (z : P) : P := (z.1, -z.2)
def east (z : P) : P := (max z.1 0 + z.2, min z.1 0 - z.2)
def west (z : P) : P := (-(east z).1, (east z).2)

lemma downCont : Continuous down := by unfold down; fun_prop
lemma eastCont : Continuous east := by unfold east; fun_prop
lemma westCont : Continuous west := by unfold west east; fun_prop

lemma downInj : Injective down := by
  intro a b h
  simpa [down, Prod.ext_iff] using h

lemma eastInj : Injective east := by
  intro a b h
  have add (z : P) : (east z).1 + (east z).2 = z.1 := by
    simp only [east]
    linarith [max_add_min z.1 0]
  have ht : a.1 = b.1 := by rw [← add a, ← add b, h]
  have he := congrArg Prod.fst h
  simp only [east, ht, add_right_inj] at he
  exact Prod.ext ht he

lemma westInj : Injective west := by
  intro a b h
  apply eastInj
  simpa [west, Prod.ext_iff] using h

lemma downEq (z : P) (hz : z ∈ Box) (w : P) (hw : w ∈ Box) :
    id z = down w ↔ z.2 = 0 ∧ w.2 = 0 ∧ z.1 = w.1 := by
  have hz' := hz.2.1
  have hw' := hw.2.1
  simp only [down, id_eq, Prod.ext_iff]
  grind

lemma eastEq (z : P) (hz : z ∈ Box) (w : P) (hw : w ∈ Box) :
    id z = east w ↔ z.2 = 0 ∧ w.2 = 0 ∧ z.1 = w.1 ∧ 0 ≤ z.1 := by
  have hz' := hz.2.1
  have hw' := hw.2.1
  simp only [east, id_eq, Prod.ext_iff, max_def, min_def]
  split_ifs <;> grind

lemma westEq (z : P) (hz : z ∈ Box) (w : P) (hw : w ∈ Box) :
    id z = west w ↔ z.2 = 0 ∧ w.2 = 0 ∧ -z.1 = w.1 ∧ z.1 ≤ 0 := by
  have hz' := hz.2.1
  have hw' := hw.2.1
  simp only [west, east, id_eq, Prod.ext_iff, max_def, min_def]
  split_ifs <;> grind

lemma southEq (z : P) (hz : z ∈ Box) (w : P) (hw : w ∈ Box) :
    east z = west w ↔ z.2 = 0 ∧ w.2 = 0 ∧ z.1 = w.1 ∧ z.1 ≤ 0 := by
  have hz' := hz.2.1
  have hw' := hw.2.1
  simp only [west, east, Prod.ext_iff, max_def, min_def]
  split_ifs <;> grind

lemma squareNear : I ×ˢ I ∈ 𝓝 (0 : P) := by
  have hn : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  rw [nhds_prod_eq]
  exact prod_mem_prod hn hn

lemma eastCover {x y : ℝ} (hx : x ∈ J) (hy : y ∈ I) (hs : y ≤ 0) :
    ∃ z ∈ Box, east z = (x, y) := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hy0 := hy.1
  refine ⟨(x + y, min x (-y)), ?_, ?_⟩
  · simp only [Box, I, J, mem_prod, mem_Icc, min_def]
    split <;> grind
  · simp only [east, Prod.mk.injEq, min_def, max_def]
    split_ifs <;> grind

omit [TopologicalSpace X] [T2Space X] in
lemma twoCover (g h : P → X) :
    Prod.fst '' (panel id g ∪ panel down h) ∈ 𝓝 (0 : P) := by
  apply mem_of_superset squareNear
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change y ∈ I at hy
  rcases le_total 0 y with hs | hs
  · exact ⟨(_, g (x,y)), Or.inl ⟨(x,y), ⟨hx, hs, hy.2⟩, rfl⟩, rfl⟩
  · have hn : -y ∈ J := ⟨by linarith, by linarith [hy.1]⟩
    exact ⟨(down (x,-y), h (x,-y)), Or.inr ⟨(x,-y), ⟨hx, hn⟩, rfl⟩, by simp [down]⟩

omit [TopologicalSpace X] [T2Space X] in
lemma threeCover (g h l : P → X) :
    Prod.fst '' (panel id g ∪ panel east h ∪ panel west l) ∈ 𝓝 (0 : P) := by
  apply mem_of_superset squareNear
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change x ∈ I at hx
  change y ∈ I at hy
  rcases le_total 0 y with hs | hs
  · exact ⟨((x,y), g (x,y)), Or.inl (Or.inl ⟨(x,y), ⟨hx, hs, hy.2⟩, rfl⟩), rfl⟩
  rcases le_total 0 x with ht | ht
  · obtain ⟨z, hz, he⟩ := eastCover (x := x) ⟨ht, hx.2⟩ hy hs
    exact ⟨(east z, h z), Or.inl (Or.inr ⟨z, hz, rfl⟩), he⟩
  · obtain ⟨z, hz, he⟩ := eastCover (x := -x) ⟨by linarith, by linarith [hx.1]⟩ hy hs
    exact ⟨(west z, l z), Or.inr ⟨z, hz, rfl⟩, by simp [west, he]⟩

/-! At a triple point, orient three short arcs away from their common point. -/

def joinRays (a b : ℝ → X) (t : ℝ) := if 0 ≤ t then a t else b (-t)

def Apart (a b : ℝ → X) : Prop :=
  ∀ t ∈ J, ∀ u ∈ J, a t = b u → t = 0 ∧ u = 0

omit [TopologicalSpace X] [T2Space X] in
lemma Apart.flip {a b : ℝ → X} (h : Apart a b) : Apart b a :=
  fun _ ht _ hu e => (h _ hu _ ht e.symm).symm

lemma negI {t : ℝ} (ht : t ∈ I) : -t ∈ I :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma negJ {t : ℝ} (ht : t ∈ I) (h : t ≤ 0) : -t ∈ J :=
  ⟨by linarith, by linarith [ht.1]⟩

namespace Ray

variable {x : X} {a b c : ℝ → X}

omit [T2Space X] in
lemma reverse (ha : Ray a x) (hb : Ray b x) (t : ℝ) :
    joinRays a b t = joinRays b a (-t) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [joinRays, h.not_ge, h.le]
  · simp [joinRays, ha.zero, hb.zero]
  · simp [joinRays, h.le, h.not_ge]

omit [T2Space X] in
lemma arc (ha : Ray a x) (hb : Ray b x) (hab : Apart a b) : Arc (joinRays a b) x := by
  refine ⟨?_, ?_, by simp [joinRays, ha.zero]⟩
  · have hl : ContinuousOn (joinRays a b) (Icc (-1) 0) := by
      have hm : MapsTo (fun t : ℝ => -t) (Icc (-1) 0) J :=
        fun t ht => negJ ⟨ht.1, ht.2.trans zero_le_one⟩ ht.2
      apply (hb.cont.comp' continuous_neg.continuousOn hm).congr
      intro t ht
      rw [ha.reverse hb, joinRays, if_pos (neg_nonneg.mpr ht.2)]
    have hr : ContinuousOn (joinRays a b) J :=
      ha.cont.congr (fun _ ht => if_pos ht.1)
    simpa only [J, Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one] using
      hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
  · intro t ht u hu he
    unfold joinRays at he
    split_ifs at he with h k k
    · exact ha.inj ⟨h, ht.2⟩ ⟨k, hu.2⟩ he
    · obtain ⟨ht0, hu0⟩ := hab _ ⟨h, ht.2⟩ _ (negJ hu (le_of_not_ge k)) he
      linarith
    · obtain ⟨hu0, ht0⟩ := hab _ ⟨k, hu.2⟩ _ (negJ ht (le_of_not_ge h)) he.symm
      linarith
    · exact neg_injective (hb.inj (negJ ht (le_of_not_ge h)) (negJ hu (le_of_not_ge k)) he)

omit [T2Space X] in
lemma common (ha : Ray a x) (hc : Ray c x) (hab : Apart a b) (hac : Apart a c)
    (hbc : Apart b c) (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) :
    joinRays a b t = joinRays a c s ↔ t = s ∧ 0 ≤ t := by
  constructor
  · intro he
    have ht0 : 0 ≤ t := by
      by_contra! hn
      rw [joinRays, if_neg hn.not_ge, joinRays] at he
      split at he
      next hs0 =>
        have e := (hab _ ⟨hs0, hs.2⟩ _ (negJ ht hn.le) he.symm).2
        linarith
      next hs0 =>
        have e := (hbc _ (negJ ht hn.le) _ (negJ hs (le_of_not_ge hs0)) he).1
        linarith
    have he' : joinRays a c t = joinRays a c s := by simpa [joinRays, ht0] using he
    exact ⟨(ha.arc hc hac).inj ht hs he', ht0⟩
  · rintro ⟨rfl, ht0⟩
    simp [joinRays, ht0]

end Ray

namespace Faces

variable {i j k : Fin n} {x : X} {a b : ℝ → X}

omit [T2Space X] in
lemma separate (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : Ray a x) (hb : Ray b x)
    (ma : MapsTo a J (F.face i ∩ F.face j))
    (mb : MapsTo b J (F.face i ∩ F.face k)) : Apart a b := by
  intro t ht u hu e
  have he : a t = a 0 :=
    F.triple i j k hij hik hjk _ (ma ht).1 (ma ht).2 (e.symm ▸ (mb hu).2)
      _ (ma inJ).1 (ma inJ).2 (by rw [ha.zero, ← hb.zero]; exact (mb inJ).2)
  exact ⟨ha.inj ht inJ he, hb.inj hu inJ (by rw [← e, he, ha.zero, hb.zero])⟩

omit [T2Space X] in
lemma joinBorder (hij : i ≠ j) (hik : i ≠ k)
    (ma : MapsTo a J (F.face i ∩ F.face j))
    (mb : MapsTo b J (F.face i ∩ F.face k)) :
    MapsTo (joinRays a b) I (range (F.border i)) ∧
    MapsTo (joinRays a b) I (F.face j ∪ F.face k) := by
  suffices h : MapsTo (joinRays a b) I (range (F.border i) ∩ (F.face j ∪ F.face k)) from
    ⟨fun _ ht => (h ht).1, fun _ ht => (h ht).2⟩
  intro t ht
  unfold joinRays
  split
  next ht0 =>
    obtain ⟨hi, hj⟩ := ma (show t ∈ J from ⟨ht0, ht.2⟩)
    exact ⟨F.onBorder hij hi hj, Or.inl hj⟩
  next ht0 =>
    obtain ⟨hi, hk⟩ := mb (negJ ht (le_of_not_ge ht0))
    exact ⟨F.onBorder hik hi hk, Or.inr hk⟩

lemma doubleChart (hij : i ≠ j) (hi : x ∈ F.face i) (hj : x ∈ F.face j)
    (only : ∀ k, x ∈ F.face k → k = i ∨ k = j) : Chart x := by
  obtain ⟨a, ha, ma⟩ := F.pairArc hij hi hj only
  obtain ⟨g, u⟩ := F.patch ha (i := i) (fun _ ht => F.onBorder hij (ma ht).1 (ma ht).2)
  obtain ⟨h, v⟩ := F.patch ha (i := j) (fun _ ht => F.onBorder hij.symm (ma ht).2 (ma ht).1)
  have hab : Match (panel id g) (panel down h) :=
    u.matchPanels v hij (r := Eq) downEq fun _ ht _ hs =>
      ⟨ha.inj ht hs, congrArg a⟩
  refine graphChart x ((panelCompact continuous_id u.cont).union (panelCompact downCont v.cont))
    ((panelMatch injective_id u.inj).join (panelMatch downInj v.inj) hab) ?_
    (twoCover g h) (F.nearAll ?_)
  · exact Or.inl ⟨(0, 0), ⟨inI, inJ⟩, Prod.ext rfl ((u.edge 0 inI).trans ha.zero)⟩
  · intro l hl
    rcases only l hl with rfl | rfl
    · exact u.nearPanel id subset_union_left
    · exact v.nearPanel down subset_union_right

lemma tripleChart (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x ∈ F.face i) (hj : x ∈ F.face j) (hk : x ∈ F.face k) : Chart x := by
  obtain ⟨a, ha, ma⟩ := F.seamRay hij hi hj
  obtain ⟨b, hb, mb⟩ := F.seamRay hik hi hk
  obtain ⟨c, hc, mc⟩ := F.seamRay hjk hj hk
  have ma' : MapsTo a J (F.face j ∩ F.face i) := fun _ ht => (ma ht).symm
  have mb' : MapsTo b J (F.face k ∩ F.face i) := fun _ ht => (mb ht).symm
  have mc' : MapsTo c J (F.face k ∩ F.face j) := fun _ ht => (mc ht).symm
  have ab := F.separate hij hik hjk ha hb ma mb
  have ac := F.separate hij.symm hjk hik ha hc ma' mc
  have bc := F.separate hik.symm hjk.symm hij hb hc mb' mc'
  have e := F.joinBorder hij hik ma mb
  have only := F.threeOnly hij hik hi hj hk (ha.arc hb ab) e.1 e.2
  obtain ⟨g, u⟩ := F.patch (ha.arc hb ab) e.1
  obtain ⟨h, v⟩ := F.patch (ha.arc hc ac) (F.joinBorder hij.symm hjk ma' mc).1
  obtain ⟨l, w⟩ := F.patch (hb.arc hc bc) (F.joinBorder hik.symm hjk.symm mb' mc').1
  have uv : Match (panel id g) (panel east h) :=
    u.matchPanels v hij (r := fun t s => t = s ∧ 0 ≤ t) eastEq (ha.common hc ab ac bc)
  have uw : Match (panel id g) (panel west l) := by
    apply u.matchPanels w hik (r := fun t s => -t = s ∧ t ≤ 0) westEq
    intro t ht s hs
    rw [ha.reverse hb, hb.common hc ab.flip bc ac _ (negI ht) _ hs, neg_nonneg]
  have vw : Match (panel east h) (panel west l) := by
    apply v.matchPanels w hjk (r := fun t s => t = s ∧ t ≤ 0) southEq
    intro t ht s hs
    rw [ha.reverse hc, hb.reverse hc, hc.common hb ac.flip bc.flip ab _ (negI ht) _ (negI hs),
      neg_nonneg, neg_inj]
  have cross : Match (panel id g ∪ panel east h) (panel west l) := by
    rintro y (hy | hy)
    · exact uw y hy
    · exact vw y hy
  refine graphChart x (((panelCompact continuous_id u.cont).union
    (panelCompact eastCont v.cont)).union (panelCompact westCont w.cont))
    (((panelMatch injective_id u.inj).join (panelMatch eastInj v.inj) uv).join
      (panelMatch westInj w.inj) cross) ?_ (threeCover g h l) (F.nearAll ?_)
  · exact Or.inl (Or.inl ⟨(0, 0), ⟨inI, inJ⟩,
      Prod.ext rfl ((u.edge 0 inI).trans (ha.arc hb ab).zero)⟩)
  · intro m hm
    rcases only m hm with rfl | rfl | rfl
    · exact u.nearPanel id (subset_union_left.trans subset_union_left)
    · exact v.nearPanel east (subset_union_right.trans subset_union_left)
    · exact w.nearPanel west subset_union_right

include F in
theorem chart (x : X) : Chart x := by
  obtain ⟨i, hi⟩ := F.cover x
  by_cases h : ∀ j, x ∈ F.face j → j = i
  · exact F.single hi h
  push Not at h
  obtain ⟨j, hj, hji⟩ := h
  by_cases h : ∀ k, x ∈ F.face k → k = i ∨ k = j
  · exact F.doubleChart hji.symm hi hj h
  push Not at h
  obtain ⟨k, hk, hki, hkj⟩ := h
  exact F.tripleChart hji.symm hki.symm hkj.symm hi hj hk

end Faces

end DiskGluing

open DiskGluing Set Topology

theorem OMA.solution : OMA.R_wp_more_than_seven_faces_R1.H2 := by
  intro n r seam hr hclosed x
  obtain ⟨hinj, hedge, harc, hthree⟩ := hr
  let : T2Space (Quotient r) := quotientT2 r hclosed
  let f : Fin n → D → Quotient r := fun i d => Quotient.mk r (i, d)
  have he (i j : Fin n) (d : D) : f i d ∈ range (f j) ↔ d ∈ seam i j := by
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, Quotient.exact he.symm⟩
    · rintro ⟨e, he⟩
      exact ⟨e, (Quotient.sound he).symm⟩
  have hem (i : Fin n) : IsEmbedding (f i) := by
    have hc : Continuous (f i) :=
      isQuotientMap_quotient_mk'.continuous.comp (continuous_const.prodMk continuous_id)
    exact (hc.isClosedEmbedding (fun d e h => hinj i d e (Quotient.exact h))).isEmbedding
  have cover : ∀ y, ∃ i, y ∈ range (f i) := by
    intro y
    obtain ⟨⟨i, d⟩, rfl⟩ := Quotient.exists_rep y
    exact ⟨i, d, rfl⟩
  refine Faces.chart (X := Quotient r) ⟨f, hem, cover, ?_, ?_, ?_⟩ x
  · intro i d
    simp only [he]
    exact hedge i d
  · intro i j hij
    have eq : {d : D | f i d ∈ range (f j)} = seam i j := Set.ext (he i j)
    rw [eq]
    exact harc i j hij
  · rintro i j k hij hik hjk _ ⟨d, rfl⟩ hdj hdk _ ⟨e, rfl⟩ hej hek
    exact congrArg (f i) (hthree i j k hij hik hjk
      ⟨(he i j d).mp hdj, (he i k d).mp hdk⟩
      ⟨(he i j e).mp hej, (he i k e).mp hek⟩)

end
