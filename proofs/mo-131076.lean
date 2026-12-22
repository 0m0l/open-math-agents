import OMAStatements.S_mo_131076

/-!
# Arbitrary lower semicontinuous regular genera, even with prescribed critical values
Source: https://mathoverflow.net/questions/131076/complex-morse-function-on-a-four-manifold
Credit: @Cameron-Lyons

For a holomorphic Morse function on a second countable complex surface,
the critical values are countable, and the genus on their complement is
lower semicontinuous. Conversely take ANY countable set of critical
values and any such profile, with values 0, 1, ... or infinity. One can
realize them with connected regular fibers and just one critical point
over each prescribed critical value. The surface need not be compact or
Stein. Without critical values the construction is simply a projection.
The realization concerns arbitrary complex surfaces, with no boundary.

Here are the classical geometric identifications and the application of
the formal theorem. First, genusGE really measures genus. An orientable
surface with k handles contains k disjoint punctured tori. Each carries
K₅: quotient the square grid by the kernel of (a,b) ↦ a+2b mod 5 and
delete a disk in one face. Small open neighborhoods of the compact edge
images provide the corridors, also in an ambient manifold. Use the same
corridor in both directions and tiny neighborhoods at the vertices.
Conversely the conditions give k disjoint compact connected images.
Enclose them in disjoint compact connected subsurfaces, using a smooth
cutoff and a regular superlevel in each neighborhood. Each subsurface
has positive genus. Otherwise draw in the plane and perturb to polygonal
general position while keeping independent edges disjoint, contradicting
the odd crossing parity for independent K₅ edges (A. Skopenkov, Invariants
of graph drawings in the plane, Lemma 1.4.3, arXiv:1805.10237).
Disjoint handles add by the usual intersection pairing. This explains
the definition without any differentiability requirement on the paths.

For the fixed levels take the nonsingular complex curve
  Y = {(z,w) : w² = sin(πz)},   V n = {|z| < n+1/2} in Y.
Over the closed disk the two sheets join at 2n+1 simple branch points.
The cover is connected and the boundary is connected by odd monodromy.
Lifting a triangulation with branch points as vertices gives Euler
characteristic 2-(2n+1) = 1-2n, hence genus n, unchanged on taking the
interior. These give exactly the levels required in main.

The formal proof below establishes persistence in submersion charts,
constancy precisely for relatively closed thresholds on connected sets
of regular values, simultaneous extension from a relative set, and the
open-domain realization with connected total space and fibers. It also
proves that points over a prescribed sequence can escape a compact
exhaustion. No assumption of local triviality over a regular value is made.

To prescribe critical values enumerate them without repetition. Take
the projection on the domain constructed below and blow up one point
in each listed fiber. In the infinite case use the escape conclusion with
an increasing compact exhaustion by interiors. The centers are closed
and locally finite, so ordinary point blow-ups can be made simultaneously.
The two charts give the base coordinate relative to its chosen value as
u and uv. There is precisely one nondegenerate critical point and all
other fibers are unchanged. This geometric last step is outside Lean.

For proper maps the usual Ehresmann argument gives constancy on connected
regular regions. For compact fibers with boundary also require the
boundary restriction to be submersive. Earlier discussion in the source
and the site note by @alecdibble cover properness and an example of a jump.
-/

namespace OMA.S_mo_131076

open Filter Function Set Metric Topology Manifold
open scoped Classical Topology Manifold ContDiff unitInterval

noncomputable section

/-! ## Transporting a finite drawing by sections through its vertices -/

section

variable {X : Type} [TopologicalSpace X] {p : X → ℂ} {t : ℂ}
  {W : Set X} {x y z : X}

/-- A germ of a section through x. Only the limit at t is needed. -/
def Through (p : X → ℂ) (t : ℂ) (x : X) (a : ℂ → X) : Prop :=
  Tendsto a (𝓝 t) (𝓝 x) ∧ ∀ᶠ r in 𝓝 t, p (a r) = r

def Movable (p : X → ℂ) (t : ℂ) (W : Set X) (x y : X) : Prop :=
  ∀ a b, Through p t x a → Through p t y b →
    ∀ᶠ r in 𝓝 t, JoinedIn (W ∩ fiber p r) (a r) (b r)

lemma Movable.symm (h : Movable p t W x y) : Movable p t W y x :=
  fun a b ha hb => (h b a hb ha).mono fun _ e => e.symm

lemma Movable.trans (h : Movable p t W x y) (g : Movable p t W y z)
    (s : ∃ b, Through p t y b) : Movable p t W x z := by
  obtain ⟨b,hb⟩ := s
  exact fun a c ha hc => ((h a b ha hb).and (g b c hb hc)).mono fun _ e => e.1.trans e.2

lemma box_move {A : Set X} (hA : IsOpen A)
    (h : ∀ u ∈ A, ∀ v ∈ A, p u = p v → JoinedIn (W ∩ fiber p (p u)) u v)
    (hx : x ∈ A) (hy : y ∈ A) : Movable p t W x y := by
  intro a b ha hb
  filter_upwards [ha.1 (hA.mem_nhds hx),hb.1 (hA.mem_nhds hy),ha.2,hb.2]
    with r hra hrb ea eb
  simpa only [ea] using h (a r) hra (b r) hrb (ea.trans eb.symm)

end

/-! ## A clopen argument along each edge -/

section

variable {X : Type} [TopologicalSpace X] {p : X → ℂ} {t : ℂ}
  {W : Set X} {x y z : X}

lemma locally_iff_constant {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {P : A → Prop} (h : ∀ i, ∀ᶠ j in 𝓝 i, P i ↔ P j)
    {a : A} (ha : P a) (b : A) : P b := by
  have hc : IsClopen {i | P i} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun i hi =>
        (h i).mono fun _ e => mt e.mpr hi
    · exact isOpen_iff_mem_nhds.mpr fun i hi =>
        (h i).mono fun _ e => e.mp hi
  have hb : b ∈ {i | P i} := by rw [hc.eq_univ ⟨a,ha⟩]; exact mem_univ _
  exact hb

lemma propagate (hs : ∀ a ∈ fiber p t, ∃ b, Through p t a b)
    (hl : ∀ a ∈ W ∩ fiber p t, ∃ A : Set X, IsOpen A ∧ a ∈ A ∧
      ∀ u ∈ A, ∀ v ∈ A, p u = p v → JoinedIn (W ∩ fiber p (p u)) u v)
    (h : JoinedIn (W ∩ fiber p t) x y) : Movable p t W x y := by
  let g := h.somePath
  have hg (i) : g i ∈ W ∩ fiber p t := h.somePath_mem i
  have here (a) (ha : a ∈ W ∩ fiber p t) : Movable p t W a a := by
    obtain ⟨A,ho,hA,hh⟩ := hl _ ha
    exact box_move ho hh hA hA
  let P (i : I) := Movable p t W x (g i)
  have openTest (i) : ∀ᶠ j in 𝓝 i, P i ↔ P j := by
    obtain ⟨A,ho,hA,hh⟩ := hl _ (hg i)
    filter_upwards [(ho.preimage g.continuous).mem_nhds hA] with j hj
    have near : Movable p t W (g i) (g j) := box_move ho hh hA hj
    exact ⟨fun hi => Movable.trans hi near (hs _ (hg i).2),
      fun hj' => Movable.trans hj' near.symm (hs _ (hg j).2)⟩
  have hz : P 0 := by
    unfold P
    rw [g.source]
    exact here x h.source_mem
  have he := locally_iff_constant openTest hz 1
  unfold P at he
  rwa [g.target] at he

end

/-! ## Submersion coordinates in Mathlib -/

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  {p : M → ℂ} {t : ℂ} {W : Set M} {x y z : M}

lemma local_product (h : IsSubmersionAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω p x) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F)
      (e : OpenPartialHomeomorph M (ℂ × F)) (c : OpenPartialHomeomorph ℂ ℂ),
      x ∈ e.source ∧ ∀ a ∈ e.source, p a ∈ c.source ∧ c (p a) = (e a).1 := by
  refine ⟨h.complement,inferInstance,inferInstance,
    h.domChart.transHomeomorph h.equiv.toHomeomorph,h.codChart,?_,?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_source]
    exact h.mem_domChart_source
  · intro a ha
    rw [OpenPartialHomeomorph.transHomeomorph_source] at ha
    refine ⟨h.source_subset_preimage_source ha,?_⟩
    let φ := h.domChart.extend 𝓘(ℂ, ℂ × ℂ)
    have hφ : a ∈ φ.source := by simpa [φ]
    have he := h.writtenInCharts (φ.map_source hφ)
    change h.codChart (p (φ.symm (φ a))) = (h.equiv (φ a)).1 at he
    rw [φ.left_inv hφ] at he
    exact he

end

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  {p : M → ℂ} {t : ℂ} {W : Set M} {x y z : M}

lemma section_at (h : regular p t) (hx : x ∈ fiber p t) :
    ∃ a, Through p t x a := by
  obtain ⟨F,hF,hC,e,c,hx',he⟩ := local_product (h x hx)
  obtain ⟨hc,hc'⟩ := he x hx'
  change p x = t at hx
  subst t
  let g (r : ℂ) := (c r, (e x).2)
  have ht : Tendsto g (𝓝 (p x)) (𝓝 (e x)) := by
    have h0 : ContinuousAt g (p x) :=
      (c.continuousAt hc).prodMk continuousAt_const
    have hg : g (p x) = e x := Prod.ext hc' rfl
    simpa only [hg] using h0.tendsto
  refine ⟨e.symm ∘ g,?_,?_⟩
  · have h' := (e.continuousAt_symm (e.map_source hx')).tendsto.comp ht
    rwa [e.left_inv hx'] at h'
  · filter_upwards [ht (e.open_target.mem_nhds (e.map_source hx')),
      c.open_source.mem_nhds hc] with r hr hcr
    have hr' : g r ∈ e.target := hr
    change p (e.symm (g r)) = r
    obtain ⟨hp,hp'⟩ := he _ (e.map_target hr')
    apply c.injOn hp hcr
    rw [hp',e.right_inv hr']

end

/-! ## Convex slices provide the small boxes used for propagation -/

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  {p : M → ℂ} {t : ℂ} {W : Set M} {x y z : M}

lemma nearby_box (h : regular p t) (hW : IsOpen W) (hx : x ∈ W ∩ fiber p t) :
    ∃ A : Set M, IsOpen A ∧ x ∈ A ∧
      ∀ u ∈ A, ∀ v ∈ A, p u = p v → JoinedIn (W ∩ fiber p (p u)) u v := by
  obtain ⟨F,hF,hC,e,c,hx',he⟩ := local_product (h x hx.2)
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  have h' := e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (h'.mem_nhds
    (mem_image_of_mem e (show x ∈ W ∩ e.source from ⟨hx.1,hx'⟩)))
  let B := ball (e x) r
  refine ⟨e.source ∩ e ⁻¹' B,e.isOpen_inter_preimage isOpen_ball,
    ⟨hx',mem_ball_self hr⟩,?_⟩
  rintro u ⟨hu,hbu⟩ v ⟨hv,hbv⟩ huv
  let S := B ∩ ({c (p u)} ×ˢ (univ : Set F))
  have cu : e u ∈ S := ⟨hbu,(he u hu).2.symm,mem_univ _⟩
  have cv : e v ∈ S := ⟨hbv,((he v hv).2.symm.trans (congrArg c huv.symm)),mem_univ _⟩
  have hconv : Convex ℝ S :=
    (convex_ball _ _).inter ((convex_singleton _).prod convex_univ)
  have hc := (hconv.isPathConnected ⟨_,cu⟩).joinedIn _ cu _ cv
  have hs : S ⊆ e.target := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := hr' hy.1
    exact e.map_source ha.2
  have hj := hc.map_continuousOn (e.continuousOn_symm.mono hs)
  rw [e.left_inv hu,e.left_inv hv] at hj
  apply hj.mono
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hr' ha.1
  rw [e.left_inv hy.2]
  exact ⟨hy.1,c.injOn (he y hy.2).1 (he u hu).1 ((he y hy.2).2.trans ha.2.1)⟩

end

/-! ## Lower semicontinuity at a single regular value and constancy -/

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  {p : M → ℂ} {t : ℂ} {W : Set M} {x y z : M}

lemma persists (h : regular p t) (k : ℕ) (hg : genusGE (fiber p t) k) :
    ∀ᶠ z in 𝓝 t, genusGE (fiber p z) k := by
  obtain ⟨v,W,ho,hd,he⟩ := hg
  have hv (i a) : v i a ∈ fiber p t := (he i a a).source_mem.2
  choose g hs using (fun i a => section_at h (hv i a))
  have edges : ∀ᶠ z in 𝓝 t, ∀ i a b, JoinedIn (W i a b ∩ fiber p z) (g i a z) (g i b z) := by
    simp only [eventually_all]
    intro i a b
    exact propagate (fun _ hx => section_at h hx)
      (fun _ hx => nearby_box h (ho i a b) hx) (he i a b) _ _ (hs i a) (hs i b)
  exact edges.mono fun r h' => ⟨fun i a => g i a r,W,ho,hd,h'⟩

lemma constancy {A : Set ℂ} (ha : IsPreconnected A) (h : ∀ t ∈ A, regular p t) :
    (∀ s ∈ A, ∀ t ∈ A, ∀ k, genusGE (fiber p s) k ↔ genusGE (fiber p t) k) ↔
      ∀ k, IsClosed {t : A | genusGE (fiber p t.1) k} := by
  constructor
  · intro he k
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact Eventually.of_forall fun s => mt (he _ t.2 _ s.2 k).mpr ht
  · intro hc
    let _ := isPreconnected_iff_preconnectedSpace.mp ha
    have test (k : ℕ) (s : A) :
        ∀ᶠ t : A in 𝓝 s, genusGE (fiber p s.1) k ↔ genusGE (fiber p t.1) k := by
      by_cases hs : genusGE (fiber p s.1) k
      · have hm := persists (h _ s.2) k hs
        exact (continuous_subtype_val.continuousAt.eventually hm).mono
          fun _ ht => iff_of_true hs ht
      · exact (eventually_mem_set.mpr ((hc k).isOpen_compl.mem_nhds hs)).mono
          fun _ ht => iff_of_false hs ht
    intro s hs t ht k
    exact ⟨fun he => locally_iff_constant (test k) (a := ⟨s,hs⟩) he ⟨t,ht⟩,
      fun he => locally_iff_constant (test k) (a := ⟨t,ht⟩) he ⟨s,hs⟩⟩

end

/-! ## Realizing the thresholds by an open domain in a product -/

section

variable {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

lemma genusGE.map {X : Type} [TopologicalSpace X] {S : Set X} {T : Set Y} {k}
    (h : genusGE S k) {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hm : MapsTo f S T)
    (hl : LeftInvOn g f S) : genusGE T k := by
  obtain ⟨v,W,ho,hd,he⟩ := h
  refine ⟨fun i a => f (v i a), fun i a b => g ⁻¹' W i a b,
    fun i a b => (ho i a b).preimage hg,?_,?_⟩
  · intro i a b j c d h'
    exact (hd i a b j c d h').preimage _
  intro i a b
  apply ((he i a b).map hf).mono
  rintro _ ⟨x,⟨hw,hx⟩,rfl⟩
  exact ⟨by simpa only [mem_preimage,hl hx],hm hx⟩

lemma realizes (hV : levels V) (hU : Antitone U) (h₀ : U 0 = univ)
    (t : ℂ) (k : ℕ) : genusGE (domain U V ∩ fiber Prod.fst t) k ↔ t ∈ U k := by
  constructor
  · intro h
    by_contra hn
    cases k with
    | zero => exact hn (h₀.symm ▸ mem_univ _)
    | succ k =>
      have ht : MapsTo (Prod.snd : ℂ × Y → Y) (domain U V ∩ fiber Prod.fst t) (V k) := by
        rintro ⟨z,y⟩ ⟨hd,hz⟩
        change z = t at hz
        subst z
        obtain ⟨n,ha,hb⟩ := mem_iUnion.mp hd
        have hn' : n ≤ k := le_of_not_gt fun e => hn (hU e ha)
        exact hV.1 hn' hb
      have h' : genusGE (V k) (k+1) := h.map continuous_snd
        (continuous_const.prodMk continuous_id) ht (g := Prod.mk t) (by
          rintro ⟨z,y⟩ ⟨_,hz⟩
          exact Prod.ext (Eq.symm hz) rfl)
      exact (Nat.not_succ_le_self k) ((hV.2.2.2 _ _).mp h')
  · intro ht
    have h := (hV.2.2.2 k k).mpr le_rfl
    apply h.map (f := Prod.mk t) (continuous_const.prodMk continuous_id) continuous_snd
    · exact fun y hy => ⟨mem_iUnion.mpr ⟨k,ht,hy⟩,rfl⟩
    · exact fun _ _ => rfl

end

/-! ## Connected fibers and total space -/

section

variable {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

lemma vertical_paths (hV : levels V) (h₀ : U 0 = univ) (t : ℂ) :
    IsPathConnected (domain U V ∩ fiber Prod.fst t) := by
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  refine ⟨(t,w),⟨mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩,rfl⟩,?_⟩
  rintro ⟨z,y⟩ ⟨hd,hz⟩
  change z = t at hz
  subst z
  obtain ⟨n,hn,hy⟩ := mem_iUnion.mp hd
  have e := (hV.2.2.1 n).joinedIn w (hV.1 (Nat.zero_le _) hw) y hy
  apply (e.map (f := Prod.mk t) (continuous_const.prodMk continuous_id)).mono
  rintro _ ⟨y,hy',rfl⟩
  exact ⟨mem_iUnion.mpr ⟨n,hn,hy'⟩,rfl⟩

lemma whole_connected (hV : levels V) (h₀ : U 0 = univ) :
    IsPathConnected (domain U V) := by
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  have center (t : ℂ) : (t,w) ∈ domain U V :=
    mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩
  refine ⟨(0,w),center 0,?_⟩
  rintro ⟨t,y⟩ hd
  have e : JoinedIn (univ : Set ℂ) 0 t :=
    isPathConnected_univ.joinedIn _ (mem_univ _) _ (mem_univ _)
  have a : JoinedIn (domain U V) (0,w) (t,w) := by
    apply (e.map (f := fun z => (z,w)) (continuous_id.prodMk continuous_const)).mono
    rintro _ ⟨z,_,rfl⟩
    exact center z
  exact a.trans (((vertical_paths hV h₀ t).joinedIn _ ⟨center t,rfl⟩ _
    ⟨hd,rfl⟩).mono inter_subset_left)

end

/-! ## The analytic submersion in product charts -/

section

variable {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

lemma holomorphic_projection [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y] (x : ℂ × Y) :
    IsSubmersionAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω (Prod.fst : ℂ × Y → ℂ) x := by
  refine IsSubmersionAt.mk_of_charts (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ))
    (chartAt (ModelProd ℂ ℂ) x) (chartAt ℂ x.1)
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas x.1) ?_ ?_
  · rw [prodChartedSpace_chartAt]
    exact fun _ h => h.1
  · intro z _
    rw [prodChartedSpace_chartAt,chartAt_self_eq]
    rfl

end

/-! ## Allowing any prescribed exceptional set -/

/-- Extend relative thresholds simultaneously, including over a
nonclosed set of regular values. -/
lemma extend_relative (A : Set ℂ) (D : ℕ → Set A)
    (hm : Antitone D) (hz : D 0 = univ) (ho : ∀ n, IsOpen (D n)) :
    ∃ U : ℕ → Set ℂ, Antitone U ∧ U 0 = univ ∧ (∀ n, IsOpen (U n)) ∧
      ∀ k, Subtype.val ⁻¹' U k = D k := by
  let B (k) := {z : ℂ | ∀ a : A, a.1 = z → a ∈ D k}
  refine ⟨fun k => interior (B k),?_,?_,fun _ => isOpen_interior,?_⟩
  · exact fun i j h => interior_mono fun z hz a he => hm h (hz a he)
  · have h : B 0 = univ := by simp [B,hz]
    simp only [h,interior_univ]
  · intro k
    obtain ⟨S,hS,he⟩ := isOpen_induced_iff.mp (ho k)
    ext a
    constructor
    · intro h
      exact (show a.1 ∈ B k from interior_subset h) a rfl
    · intro h
      have hs : S ⊆ B k := by
        intro z h' b hbe
        rw [← he,mem_preimage,hbe]
        exact h'
      rw [← he] at h
      exact interior_maximal hs hS h

/-! ## Noncompact fibers and locally finite choices of centers -/

section

variable {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

lemma noncompact_slices [T2Space Y] (hV : levels V)
    (h₀ : U 0 = univ) (ho : ∀ n, IsOpen (U n)) (t : ℂ) :
    ¬IsCompact (domain U V ∩ fiber Prod.fst t) := by
  intro hc
  let S : Set Y := Prod.mk t ⁻¹' domain U V
  have he : Prod.snd '' (domain U V ∩ fiber Prod.fst t) = S := by
    ext y
    constructor
    · rintro ⟨⟨z,y⟩,⟨hd,hz⟩,rfl⟩
      change z = t at hz
      subst z
      exact hd
    · intro hy
      exact ⟨(t,y),⟨hy,rfl⟩,rfl⟩
  have hS : IsCompact S := he ▸ hc.image continuous_snd
  have hO : IsOpen S :=
    (isOpen_iUnion fun n => (ho n).prod (hV.2.1 n)).preimage
      (continuous_const.prodMk continuous_id)
  have cover : S ⊆ ⋃ n, V n := by
    intro y hy
    obtain ⟨n,_,hn⟩ := mem_iUnion.mp (show (t,y) ∈ domain U V from hy)
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨k,hk⟩ := hS.elim_directed_cover V hV.2.1 cover hV.1.directed_le
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  have hw' : w ∈ S := mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩
  have he' : V (k+1) ⊆ S :=
    (hV.2.2.1 (k+1)).isConnected.isPreconnected.subset_of_closure_inter_subset hO
      ⟨w,hV.1 (Nat.zero_le _) hw,hw'⟩ (by rw [hS.isClosed.closure_eq]; exact inter_subset_left)
  have e : V (k+1) = V k := Subset.antisymm (he'.trans hk) (hV.1 (Nat.le_succ _))
  have h := (hV.2.2.2 (k+1) (k+1)).mpr le_rfl
  rw [e] at h
  exact Nat.not_succ_le_self _ ((hV.2.2.2 k _).mp h)

end

section

variable {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

lemma escape [T2Space Y] (hV : levels V) (h₀ : U 0 = univ) (ho : ∀ n, IsOpen (U n))
    (b : ℕ → ℂ) (K : ℕ → Set (ℂ × Y))
    (hk : ∀ n, IsCompact (K n)) (hs : ∀ n, K n ⊆ domain U V) :
    ∃ x : ℕ → ℂ × Y, ∀ n, x n ∈ domain U V ∧ (x n).1 = b n ∧ x n ∉ K n := by
  have h (n) : ∃ x ∈ domain U V ∩ fiber Prod.fst (b n), x ∉ K n := by
    by_contra! h'
    have e : domain U V ∩ fiber Prod.fst (b n) = K n ∩ fiber Prod.fst (b n) :=
      Subset.antisymm (fun x hx => ⟨h' x hx,hx.2⟩) (inter_subset_inter_left _ (hs n))
    apply noncompact_slices hV h₀ ho (b n)
    rw [e]
    exact (hk n).inter_right (isClosed_eq continuous_fst continuous_const)
  choose x hx' he using h
  exact ⟨x,fun n => ⟨(hx' n).1,(hx' n).2,he n⟩⟩

end

end

end OMA.S_mo_131076

open OMA.S_mo_131076

theorem OMA.solution : type_of% @OMA.S_mo_131076.main := by
  refine ⟨?_,extend_relative,?_⟩
  · intro M hM hC p
    exact ⟨fun _ h => persists h,fun A => constancy⟩
  · intro Y hY hT hC hM V hV U hU h₀ ho
    exact ⟨isOpen_iUnion fun n => (ho n).prod (hV.2.1 n),
      whole_connected hV h₀,fun x _ => holomorphic_projection x,
      escape hV h₀ ho,fun t => ⟨vertical_paths hV h₀ t,realizes hV hU h₀ t⟩⟩
