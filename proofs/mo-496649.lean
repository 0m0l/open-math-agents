import OMAStatements.S_mo_496649
import Mathlib

open OMA.S_mo_496649 Set MeasureTheory
open scoped NNReal ENNReal

namespace SpecialSections
noncomputable section

def arc (C : Set E) (p q u : E) :=
  sectionBoundary C p q u ∩ halfPlane p q u

lemma section_neg (C : Set E) (p q u : E) :
    sectionBoundary C p q (-u) = sectionBoundary C p q u := by
  have hp : plane p q (-u) = plane p q u := by
    ext x
    constructor
    · rintro ⟨s,t,rfl⟩
      exact ⟨s,-t,by rw [smul_neg,neg_smul]⟩
    · rintro ⟨s,t,rfl⟩
      exact ⟨s,-t,by rw [neg_smul,smul_neg,neg_neg]⟩
  unfold sectionBoundary
  rw [hp]

lemma special_iff (C : Set E) (p q : E) :
    IsSpecialChord C p q ↔ p ∈ frontier C ∧ q ∈ frontier C ∧ p ≠ q ∧
      ∀ u : E, u ≠ 0 → inner ℝ u (q-p) = 0 →
        Measure.hausdorffMeasure 1 (arc C p q u) =
          Measure.hausdorffMeasure 1 (arc C p q (-u)) := by
  simp only [IsSpecialChord,arc,section_neg]

/-- Moving away from an interior point crosses a supporting boundary
    immediately, by taking a strict convex combination back. -/
lemma beyond {C : Set E} (hc : Convex ℝ C) {x y : E}
    (hx : x ∉ interior C) (hy : y ∈ interior C) {t : ℝ} (ht : 0 < t) :
    x + t • (x - y) ∉ C := by
  intro h
  have hn : 1 + t ≠ 0 := by linarith
  have hm := hc.combo_self_interior_mem_interior h hy
    (a := 1 / (1+t)) (b := t / (1+t)) (by positivity) (by positivity)
    (by rw [← add_div, div_self hn])
  have he : x + t • (x-y) + t • y = (1+t) • x := by module
  rw [one_div,div_eq_inv_mul,mul_smul,← smul_add,he,inv_smul_smul₀ hn] at hm
  exact hx hm

lemma plane_extend {p q u x y : E} (hx : x ∈ plane p q u) (hy : y ∈ plane p q u) (t : ℝ) :
    x + t • (x-y) ∈ plane p q u := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+t*(a-c),b+t*(b-d),by module⟩

lemma section_eq {C : Set E} (hc : IsConvexSolid C) {p q u y : E}
    (hy : y ∈ interior C) (hpl : y ∈ plane p q u) :
    sectionBoundary C p q u = frontier C ∩ plane p q u := by
  rw [hc.2.1.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    have he : x ∈ closure Cᶜ := closure_mono
      (show plane p q u \ C ⊆ Cᶜ from fun _ h => h.2) h3
    rw [closure_compl] at he
    exact ⟨⟨h1,he⟩,h2⟩
  · rintro ⟨⟨hx,hb⟩,hp⟩
    refine ⟨⟨hx,hp⟩,?_⟩
    let g : ℝ → E := fun t => x + t • (x-y)
    have hg : Continuous g := by unfold g; fun_prop
    have hs : MapsTo g (Ioi 0) (plane p q u \ C) :=
      fun t ht => ⟨plane_extend hp hpl t, beyond hc.1 hb hy ht⟩
    have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have hr : g 0 ∈ closure (plane p q u \ C) := hs.closure hg hz
    simpa only [g,zero_smul,add_zero] using hr

lemma arc_eq {C : Set E} (hc : IsConvexSolid C) {p q u y : E}
    (hy : y ∈ interior C) (hpl : y ∈ plane p q u) :
    arc C p q u = frontier C ∩ halfPlane p q u := by
  unfold arc
  rw [section_eq hc hy hpl]
  ext x
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨h,hx⟩
    obtain ⟨a,b,hb,he⟩ := hx
    exact ⟨⟨h,⟨a,b,he⟩⟩,⟨a,b,hb,he⟩⟩

/-- Plane and half-plane transport preserve the relative boundary, even
    for a section that has empty interior in the ambient space. -/
lemma map_arc {C : Set E} {p q u : E} (r : E ≃ₗᵢ[ℝ] E)
    (hp : r p = p) (hq : r q = q) (hu : r u = -u)
    (hc : ∀ x, r x ∈ C ↔ x ∈ C) :
    MapsTo r (arc C p q u) (arc C p q (-u)) := by
  have hpl : MapsTo r (plane p q u) (plane p q (-u)) := by
    rintro _ ⟨s,t,rfl⟩
    exact ⟨s,t, by rw [map_add, map_add, map_smul, map_smul, map_sub, hp, hq, hu]⟩
  have hh : MapsTo r (halfPlane p q u) (halfPlane p q (-u)) := by
    rintro _ ⟨s,t,ht,rfl⟩
    exact ⟨s,t,ht, by rw [map_add, map_add, map_smul, map_smul, map_sub, hp, hq, hu]⟩
  have hd : MapsTo r (plane p q u \ C) (plane p q (-u) \ C) :=
    fun x hx => ⟨hpl hx.1, fun h => hx.2 ((hc x).mp h)⟩
  rintro x ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  exact ⟨⟨⟨(hc x).mpr h1,hpl h2⟩,hd.closure r.continuous h3⟩,hh h4⟩

lemma arc_measure_le {C : Set E} {p q u : E} (r : E ≃ₗᵢ[ℝ] E)
    (hp : r p = p) (hq : r q = q) (hu : r u = -u)
    (hc : ∀ x, r x ∈ C ↔ x ∈ C) :
    Measure.hausdorffMeasure 1 (arc C p q u) ≤
    Measure.hausdorffMeasure 1 (arc C p q (-u)) := by
  rw [← r.isometry.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ)) (arc C p q u)]
  exact measure_mono (map_arc r hp hq hu hc).image_subset

/-- A half turn around an axis produces an actual special chord in
    the sense of the problem's Hausdorff measure definition. -/
lemma axis_special {C : Set E} {a : E}
    (hp : a ∈ frontier C) (hq : -a ∈ frontier C) (hne : a ≠ -a)
    (hc : ∀ x, (Submodule.span ℝ {a}).reflection x ∈ C ↔ x ∈ C) :
    IsSpecialChord C a (-a) := by
  refine (special_iff _ _ _).mpr ⟨hp,hq,hne,?_⟩
  intro u _ hu
  let K := Submodule.span ℝ ({a} : Set E)
  have ha : K.reflection a = a :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)
  have hb : K.reflection (-a) = -a := by rw [map_neg,ha]
  have ho : inner ℝ u a = 0 := by
    rw [inner_sub_right,inner_neg_right] at hu
    linarith
  have hr : K.reflection u = -u :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho)
  refine le_antisymm (arc_measure_le K.reflection ha hb hr hc) ?_
  have h := arc_measure_le K.reflection ha hb
    (show K.reflection (-u) = - -u by rw [map_neg,hr]) hc
  rw [neg_neg] at h
  exact h

/-- Sections need a common length, even when each side is assembled
    from several pieces that use different Euclidean isometries. -/
def Matched (A B : Set E) :=
  ∃ (m : ℕ) (s t : Fin m → Set E) (r : Fin m → E ≃ᵢ E),
    A = ⋃ i, s i ∧ B = ⋃ i, t i ∧
    (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ i, MeasurableSet (s i)) ∧ (∀ i, MeasurableSet (t i)) ∧
    ∀ i, r i '' s i = t i

lemma Matched.equal {A B : Set E} (h : Matched A B) :
    Measure.hausdorffMeasure 1 A = Measure.hausdorffMeasure 1 B := by
  obtain ⟨m,s,t,r,rfl,rfl,hs,ht,hsm,htm,hst⟩ := h
  rw [measure_iUnion (fun {i j} hij => hs i j hij) hsm,
      measure_iUnion (fun {i j} hij => ht i j hij) htm]
  exact tsum_congr (fun i => by rw [← hst i, (r i).hausdorffMeasure_image])

lemma special_of_matched {C : Set E} {p q : E}
    (hp : p ∈ frontier C) (hq : q ∈ frontier C) (hne : p ≠ q)
    (h : ∀ u : E, u ≠ 0 → inner ℝ u (q-p) = 0 →
      Matched (arc C p q u) (arc C p q (-u))) :
    IsSpecialChord C p q :=
  (special_iff _ _ _).mpr ⟨hp,hq,hne,fun u hu ho => (h u hu ho).equal⟩

/-- The unordered endpoint convention is essential here. -/
lemma count_special {C : Set E} {n : ℕ} (a : Fin n → E)
    (hsep : ∀ i j, a i = a j ∨ a i = -a j → i = j)
    (hyes : ∀ i, IsSpecialChord C (a i) (-a i))
    (hno : ∀ p q, IsSpecialChord C p q → ∃ i, s(p,q) = s(a i,-a i)) :
    (specialChords C).encard = n := by
  let f : Fin n → Sym2 E := fun i => s(a i, -a i)
  have hf : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with h|h
    · exact hsep i j (.inl h.1)
    · exact hsep i j (.inr h.1)
  have he : specialChords C = Set.range f := by
    ext z
    constructor
    · rintro ⟨p,q,rfl,h⟩
      obtain ⟨i,hi⟩ := hno p q h
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨a i, -a i, rfl, hyes i⟩
  rw [he, ← image_univ, hf.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

/- Seven independent section tests suffice with the two endpoints kept
   as six real parameters. No coordinates on the space of lines are needed. -/
abbrev Param := Fin 7 → ℝ
abbrev Endpoints := E × E

lemma escape_graph (W : Set Param) (hW : IsOpen W) (hne : W.Nonempty)
    (R : Endpoints → Param → Prop) (L : ℝ≥0)
    (h : ∀ x y a b, R x a → R y b → dist a b ≤ L * dist x y) :
    ∃ a ∈ W, ∀ x, ¬ R x a := by
  classical
  let S := {x | ∃ a, R x a}
  let f : Endpoints → Param := fun x => if hx : x ∈ S then
    Classical.choose (show ∃ a, R x a from hx) else 0
  have spec : ∀ x ∈ S, R x (f x) := by
    intro x hx
    dsimp only [f]
    rw [dif_pos hx]
    exact Classical.choose_spec (show ∃ a, R x a from hx)
  have hf : LipschitzOnWith L f S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    exact fun x hx y hy => h x y _ _ (spec x hx) (spec y hy)
  have hd : Dense (f '' S)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    refine lt_of_le_of_lt (hf.dimH_image_le.trans (dimH_mono (subset_univ S))) ?_
    rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    norm_num
  obtain ⟨a,ha,hn⟩ := dense_iff_inter_open.mp hd W hW hne
  refine ⟨a,ha,fun x hx => hn ?_⟩
  have hs : x ∈ S := ⟨a,hx⟩
  have he := h x x _ _ (spec x hs) hx
  rw [dist_self,mul_zero] at he
  exact ⟨x,hs,dist_le_zero.mp he⟩

def hit {X : Type} (C : X → Set E) (x : X) (z : Endpoints) :=
  IsSpecialChord (C x) z.1 z.2

def bad {X : Type} (C : X → Set E) (K : Set Endpoints) :=
  {x | ∃ z ∈ K, hit C x z}

/-- Projection of a prescribed transverse vector onto the moving
    normal plane. A zero projection gives a tautological equality. -/
def proj (z : Endpoints) (u : E) : E :=
  let d := z.2 - z.1
  u - (inner ℝ u d / inner ℝ d d) • d

lemma proj_perp (z : Endpoints) (u : E) :
    inner ℝ (proj z u) (z.2-z.1) = 0 := by
  by_cases hd : z.2-z.1 = 0
  · rw [hd,inner_zero_right]
  · have hn := (real_inner_self_pos.mpr hd).ne'
    unfold proj
    dsimp only
    rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hn,sub_self]

lemma proj_eq {z : Endpoints} {u : E} (h : inner ℝ u (z.2-z.1) = 0) :
    proj z u = u := by
  simp only [proj, h,zero_div,zero_smul,sub_zero]

def lengthAt (C : Set E) (z : Endpoints) (u : E) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (arc C z.1 z.2 u)

lemma proj_equal {C : Set E} {z : Endpoints} (h : IsSpecialChord C z.1 z.2) (u : E) :
    lengthAt C z (proj z u) = lengthAt C z (-(proj z u)) := by
  by_cases hz : proj z u = 0
  · rw [hz,neg_zero]
  · exact ((special_iff _ _ _).mp h).2.2.2 _ hz (proj_perp z u)

structure Regular {X : Type} [TopologicalSpace X] (C : X → Set E) (K : Set Endpoints) : Prop where
  distinct : ∀ z ∈ K, z.1 ≠ z.2
  boundary : IsClosed {w : X × K | w.2.val.1 ∈ frontier (C w.1) ∧ w.2.val.2 ∈ frontier (C w.1)}
  lengths : ∀ (w : X × K) (u : E), u ≠ 0 → inner ℝ u (w.2.val.2-w.2.val.1) = 0 →
    ContinuousAt (fun y : X × K => lengthAt (C y.1) y.2.val (proj y.2.val u)) w ∧
    ContinuousAt (fun y : X × K => lengthAt (C y.1) y.2.val (-(proj y.2.val u))) w

lemma Regular.closed {X : Type} [TopologicalSpace X] {C : X → Set E} {K : Set Endpoints}
    (h : Regular C K) : IsClosed {w : X × K | hit C w.1 w.2.val} := by
  apply isClosed_iff_frequently.mpr
  intro w hw
  have he := isClosed_iff_frequently.mp h.boundary w
    (hw.mono fun _ h' => ⟨h'.1,h'.2.1⟩)
  refine (special_iff _ _ _).mpr ⟨he.1,he.2,h.distinct _ w.2.property,?_⟩
  intro u hn hu
  obtain ⟨ha,hb⟩ := h.lengths w u hn hu
  have eq := tendsto_nhds_unique_of_frequently_eq ha.tendsto hb.tendsto
    (hw.mono fun y hy => proj_equal (C := C y.1) (z := y.2.val) hy u)
  change lengthAt (C w.1) w.2.val (proj w.2.val u) =
    lengthAt (C w.1) w.2.val (-(proj w.2.val u)) at eq
  rw [proj_eq (z := w.2.val) hu] at eq
  exact eq

/-- Closedness need only be verified on each compact test region. -/
lemma closed_bad {X : Type} [TopologicalSpace X] {C : X → Set E} {K : Set Endpoints}
    (hk : IsCompact K) (hc : IsClosed {w : X × K | hit C w.1 w.2.val}) :
    IsClosed (bad C K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have he : bad C K = Prod.fst '' {w : X × K | hit C w.1 w.2.val} := by
    ext x
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨⟨x,⟨z,hz⟩⟩,h,rfl⟩
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨z.val,z.property,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

def CanVary {X : Type} [TopologicalSpace X] (C : X → Set E) (K : Set Endpoints) :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (f : Param → X) (W : Set Param) (L : ℝ≥0),
      IsOpen W ∧ W.Nonempty ∧ MapsTo f W U ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ a ∈ W, ∀ b ∈ W,
        hit C (f a) x → hit C (f b) y → dist a b ≤ L * dist x y

/-- Signed lengths of the two open sides. The implication from a special
    chord uses only equality, with no finiteness assumption on the measures. -/
def diff (C : Set E) (z : Endpoints) (u : E) : ℝ :=
  (Measure.hausdorffMeasure 1 (arc C z.1 z.2 u)).toReal -
  (Measure.hausdorffMeasure 1 (arc C z.1 z.2 (-u))).toReal

lemma zero_diff {C : Set E} {z : Endpoints} (h : IsSpecialChord C z.1 z.2)
    {u : E} (hu : u ≠ 0) (ho : inner ℝ u (z.2-z.1) = 0) : diff C z u = 0 := by
  unfold diff
  rw [((special_iff _ _ _).mp h).2.2.2 u hu ho, sub_self]

/-- It suffices to control each test separately. The first estimate
    records the response to changing one patch and the second controls
    motion of the chord. -/
structure Tests {X : Type} [TopologicalSpace X] (C : X → Set E)
    (K : Set Endpoints) (U : Set X) where
  f : Param → X
  W : Set Param
  op : IsOpen W
  ne : W.Nonempty
  inside : MapsTo f W U
  u : Fin 7 → Endpoints → E
  nz : ∀ i z, z ∈ K → u i z ≠ 0
  perp : ∀ i z, z ∈ K → inner ℝ (u i z) (z.2-z.1) = 0
  L : ℝ≥0
  M : ℝ≥0
  response : ∀ i z, z ∈ K → ∀ a ∈ W, ∀ b ∈ W,
    dist (a i) (b i) ≤ L * dist (diff (C (f a)) z (u i z)) (diff (C (f b)) z (u i z))
  motion : ∀ i x, x ∈ K → ∀ y ∈ K, ∀ b ∈ W,
    dist (diff (C (f b)) x (u i x)) (diff (C (f b)) y (u i y)) ≤ M * dist x y

lemma canVary_of_tests {X : Type} [TopologicalSpace X] {C : X → Set E} {K : Set Endpoints}
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Nonempty (Tests C K U)) : CanVary C K := by
  intro U hop hne
  obtain ⟨T⟩ := h U hop hne
  refine ⟨T.f,T.W,T.L*T.M,T.op,T.ne,T.inside,?_⟩
  intro x hx y hy a ha b hb h1 h2
  apply (dist_pi_le_iff (by positivity : 0 ≤ ((T.L*T.M : ℝ≥0) : ℝ) * dist x y)).mpr
  intro i
  have e1 := zero_diff (C := C (T.f a)) (z := x) h1 (T.nz i x hx) (T.perp i x hx)
  have e2 := zero_diff (C := C (T.f b)) (z := y) h2 (T.nz i y hy) (T.perp i y hy)
  have hr := T.response i x hx a ha b hb
  have hm := T.motion i x hx y hy b hb
  rw [e1,dist_comm (0 : ℝ)] at hr
  rw [e2] at hm
  rw [NNReal.coe_mul,mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_left hm T.L.coe_nonneg)

/-- Lower bound by projecting onto the distance from the first
    endpoint. This does not assume differentiability or injectivity. -/
lemma length_lower {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ENNReal.ofReal (dist (g a) (g b)) ≤ Measure.hausdorffMeasure 1 (g '' Icc a b) := by
  have h : Icc (0 : ℝ) (dist (g a) (g b)) ⊆ dist (g a) '' (g '' Icc a b) := by
    rw [image_image]
    have hc : ContinuousOn (fun t => dist (g a) (g t)) (Icc a b) :=
      (LipschitzWith.dist_right (g a)).continuous.comp_continuousOn hg
    simpa only [dist_self] using intermediate_value_Icc hab hc
  have he := (LipschitzWith.dist_right (g a)).hausdorffMeasure_image_le
    (zero_le_one' ℝ) (g '' Icc a b)
  have hm := (measure_mono h).trans he
  simpa only [hausdorffMeasure_real,Real.volume_Icc,sub_zero,ENNReal.coe_one,
    ENNReal.rpow_one,one_mul] using hm

lemma length_upper {g : ℝ → E} {a b : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) :
    Measure.hausdorffMeasure 1 (g '' Icc a b) ≤ L * ENNReal.ofReal (b-a) := by
  simpa only [hausdorffMeasure_real,Real.volume_Icc,ENNReal.rpow_one] using
    hg.hausdorffMeasure_image_le (zero_le_one' ℝ)

lemma length_add {g : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hg : ContinuousOn g (Icc a c)) (hi : InjOn g (Icc a c)) :
    Measure.hausdorffMeasure 1 (g '' Icc a c) =
      Measure.hausdorffMeasure 1 (g '' Icc a b) + Measure.hausdorffMeasure 1 (g '' Icc b c) := by
  let : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure E) :=
    Measure.nullSingletonClass_hausdorff E (zero_lt_one' ℝ)
  have h1 : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl hbc
  have h2 : Icc b c ⊆ Icc a c := Icc_subset_Icc hab le_rfl
  have hm : MeasurableSet (g '' Icc b c) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono h2)).measurableSet
  have he := measure_union_add_inter (μ := Measure.hausdorffMeasure 1) (g '' Icc a b) hm
  rw [← image_union,Icc_union_Icc_eq_Icc hab hbc,← hi.image_inter h1 h2,
    Icc_inter_Icc_eq_singleton hab hbc,image_singleton,measure_singleton,add_zero] at he
  exact he

lemma length_ne_top {g : ℝ → E} {a b : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) :
    Measure.hausdorffMeasure 1 (g '' Icc a b) ≠ ∞ :=
  ne_of_lt ((length_upper hg).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

def pathLen (g : ℝ → E) (a b : ℝ) : ℝ :=
  (Measure.hausdorffMeasure 1 (g '' Icc a b)).toReal

lemma pathLen_bounds {g : ℝ → E} {a b : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hg : LipschitzOnWith L g (Icc a b)) :
    dist (g a) (g b) ≤ pathLen g a b ∧ pathLen g a b ≤ L * (b-a) := by
  constructor
  · have h := ENNReal.toReal_mono (length_ne_top hg) (length_lower hab hg.continuousOn)
    rwa [ENNReal.toReal_ofReal dist_nonneg] at h
  · have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top).ne (length_upper hg)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h

lemma pathLen_sub {g : ℝ → E} {a b x y : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) (hi : InjOn g (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    pathLen g a y - pathLen g a x = pathLen g x y := by
  have hx' : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hy' : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  unfold pathLen
  rw [length_add hx.1 hxy (hg.continuousOn.mono hy') (hi.mono hy'),
    ENNReal.toReal_add (length_ne_top (hg.mono hx')) (length_ne_top (hg.mono hs)),
    add_sub_cancel_left]

lemma pathLen_lip {g : ℝ → E} {a b : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) (hi : InjOn g (Icc a b)) :
    LipschitzOnWith L (pathLen g a) (Icc a b) := by
  have aux (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : x ≤ y) :
      dist (pathLen g a y) (pathLen g a x) ≤ L * dist y x := by
    have h := pathLen_bounds he (hg.mono (Icc_subset_Icc hx.1 hy.2))
    rw [Real.dist_eq,pathLen_sub hg hi hx hy he,abs_of_nonneg (dist_nonneg.trans h.1),
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he)]
    exact h.2
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total y x with he|he
  · exact aux y x hy hx he
  · rw [dist_comm,dist_comm x]
    exact aux x y hx hy he

open Filter
open scoped Topology

/-- The two preceding estimates squeeze the right slope of length
    between the secant speed and the nearby maximum of the speed. -/
lemma pathLen_right {g : ℝ → E} {a b x : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) (hi : InjOn g (Icc a b))
    (hd : Differentiable ℝ g) (hc : Continuous (deriv g)) (hx : x ∈ Ioo a b) :
    HasDerivWithinAt (pathLen g a) ‖deriv g x‖ (Ioi x) x := by
  have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hp : Ioc x b ∈ 𝓝[>] x := Ioc_mem_nhdsGT hx.2
  apply (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mpr
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mp
      (hd x).hasDerivAt.hasDerivWithinAt
    filter_upwards [hp, hs.norm.eventually (Ioi_mem_nhds hz)] with y hy h
    have hy' : y ∈ Icc a b := ⟨hx.1.le.trans hy.1.le,hy.2⟩
    have hlo := (pathLen_bounds hy.1.le (hg.mono (Icc_subset_Icc hx'.1 hy.2))).1
    change z < ‖slope g x y‖ at h
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le),
      inv_mul_eq_div,← dist_eq_norm_sub,dist_comm] at h
    rw [slope_def_field,pathLen_sub hg hi hx' hy' hy.1.le]
    exact h.trans_le (div_le_div_of_nonneg_right hlo (sub_nonneg.mpr hy.1.le))
  · intro z hz
    obtain ⟨r,hr,hrz⟩ := exists_between hz
    have hn : 0 ≤ r := (norm_nonneg _).trans hr.le
    have ht : {t | ‖deriv g t‖ < r} ∈ 𝓝[≥] x :=
      mem_nhdsWithin_of_mem_nhds (hc.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hr))
    obtain ⟨c,hc',hc''⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ht
    filter_upwards [hp,Ioc_mem_nhdsGT hc'] with y hy hyc
    have hy' : y ∈ Icc a b := ⟨hx.1.le.trans hy.1.le,hy.2⟩
    have hl : LipschitzOnWith (⟨r,hn⟩ : ℝ≥0) g (Icc x y) := by
      apply (convex_Icc x y).lipschitzOnWith_of_nnnorm_deriv_le (fun t _ => hd t)
      intro t ht'
      change ‖deriv g t‖ ≤ r
      exact le_of_lt (hc'' ⟨ht'.1,ht'.2.trans hyc.2⟩)
    rw [slope_def_field,pathLen_sub hg hi hx' hy' hy.1.le]
    exact lt_of_le_of_lt ((div_le_iff₀ (sub_pos.mpr hy.1)).mpr
      (pathLen_bounds hy.1.le hl).2) hrz

lemma pathLen_integral {g : ℝ → E} {a b : ℝ} {L : ℝ≥0} (hab : a ≤ b)
    (hg : LipschitzOnWith L g (Icc a b)) (hi : InjOn g (Icc a b))
    (hd : Differentiable ℝ g) (hc : Continuous (deriv g)) :
    pathLen g a b = ∫ t in a..b, ‖deriv g t‖ := by
  let : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure E) :=
    Measure.nullSingletonClass_hausdorff E (zero_lt_one' ℝ)
  have ha : pathLen g a a = 0 := by simp [pathLen]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (pathLen_lip hg hi).continuousOn (fun _ hx => pathLen_right hg hi hd hc hx)
    (hc.norm.intervalIntegrable a b),ha,sub_zero]

/-- Compare a curve to a second curve with fixed endpoints. A supporting
    unit tangent gives a lower bound on length gain at finite displacement,
    so this direction of the estimate requires no derivative under the integral. -/
lemma length_gain {f g T : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hT : ContDiff ℝ 1 T)
    (ha : g a = f a) (hb : g b = f b)
    (hn : ∀ t ∈ Icc a b, ‖T t‖ = 1)
    (ht : ∀ t ∈ Icc a b, inner ℝ (T t) (deriv f t) = ‖deriv f t‖)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hl : ∀ t ∈ Icc a b, w t ≤ -inner ℝ (deriv T t) (g t - f t)) :
    (∫ t in a..b, w t) ≤ (∫ t in a..b, ‖deriv g t‖) - (∫ t in a..b, ‖deriv f t‖) := by
  obtain ⟨df,cf⟩ := contDiff_one_iff_deriv.mp hf
  obtain ⟨dg,cg⟩ := contDiff_one_iff_deriv.mp hg
  obtain ⟨dT,cT⟩ := contDiff_one_iff_deriv.mp hT
  let P := fun t => inner ℝ (T t) (g t - f t)
  let D := fun t => inner ℝ (T t) (deriv g t - deriv f t) +
    inner ℝ (deriv T t) (g t - f t)
  have hd (t : ℝ) : HasDerivAt P (D t) t :=
    HasDerivAt.inner ℝ (dT t).hasDerivAt ((dg t).hasDerivAt.sub (df t).hasDerivAt)
  have hc : Continuous D := by
    unfold D
    exact (hT.continuous.inner (cg.sub cf)).add (cT.inner (hg.continuous.sub hf.continuous))
  have he : (∫ t in a..b, D t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable a b)]
    simp [P,ha,hb]
  have hi := hw.intervalIntegrable (μ := volume) a b
  have hj := hc.intervalIntegrable (μ := volume) a b
  have hk := cg.norm.intervalIntegrable (μ := volume) a b
  have hm := cf.norm.intervalIntegrable (μ := volume) a b
  have hle : (∫ t in a..b, w t + D t) ≤ ∫ t in a..b, ‖deriv g t‖ - ‖deriv f t‖ := by
    apply intervalIntegral.integral_mono_on hab (hi.add hj) (hk.sub hm)
    intro t h
    have hu := real_inner_le_norm (T t) (deriv g t)
    rw [hn t h,one_mul] at hu
    unfold D
    rw [inner_sub_right,ht t h]
    linarith [hl t h]
  rwa [intervalIntegral.integral_add hi hj,intervalIntegral.integral_sub hk hm,
    he,add_zero] at hle

/-- Integrating the speed costs at most a factor of two on the fixed
    parameter interval. The derivative is taken only along the last factor. -/
lemma speed_lipschitz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X × ℝ → E} {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∈ K, ∀ t : ℝ, ContDiffAt ℝ 2 g (x,t)) :
    ∃ M, LipschitzOnWith M
      (fun x => ∫ t in (-1 : ℝ)..1, ‖deriv (fun r => g (x,r)) t‖) K := by
  let D : X × ℝ → E := fun z => fderiv ℝ g z (0,1)
  let V := K ×ˢ Icc (-1 : ℝ) 1
  have hD (x : X) (hx : x ∈ K) (t : ℝ) : ContDiffAt ℝ 1 D (x,t) :=
    ((hg x hx t).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hL : LocallyLipschitzOn V D := by
    rintro ⟨x,t⟩ h
    obtain ⟨M,W,hW,hM⟩ := (hD x h.1 t).exists_lipschitzOnWith
    exact ⟨M,W,mem_nhdsWithin_of_mem_nhds hW,hM⟩
  obtain ⟨M,hM⟩ := hL.exists_lipschitzOnWith_of_compact (hK.prod isCompact_Icc)
  have he (x : X) (hx : x ∈ K) :
      deriv (fun r => g (x,r)) = fun t => D (x,t) := by
    funext t
    exact (((hg x hx t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv
  have hc (x : X) (hx : x ∈ K) : Continuous (fun t => ‖D (x,t)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hD x hx t).continuousAt.comp
      (f := fun t => (x,t)) (continuousAt_const.prodMk continuousAt_id)).norm
  refine ⟨M*2,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [he x hx,he y hy,dist_eq_norm_sub,
    ← intervalIntegral.integral_sub ((hc x hx).intervalIntegrable _ _)
      ((hc y hy).intervalIntegrable _ _)]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 : ℝ)) (b := 1) (C := (M : ℝ) * dist x y)
    (f := fun t => ‖D (x,t)‖ - ‖D (y,t)‖) (by
      intro t ht
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht' := Ioc_subset_Icc_self ht
      have hl := lipschitzOnWith_iff_dist_le_mul.mp hM (x,t) ⟨hx,ht'⟩ (y,t) ⟨hy,ht'⟩
      simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hl
      rw [dist_eq_norm_sub (D (x,t))] at hl
      rw [← dist_eq_norm_sub]
      exact (dist_norm_norm_le _ _).trans hl)
  norm_num at hn ⊢
  linarith

/-- A countable list of blocks of seven real coefficients. A bounded
    smooth increasing scalar map can be applied inside the profile. -/
abbrev Controls := ℕ → Param

/-- Convex homogeneous defining functions, with a fixed outer bound. -/
structure Shell where
  H : E → ℝ
  cont : Continuous H
  cv : ConvexOn ℝ univ H
  homog : ∀ (t : ℝ), 0 ≤ t → ∀ x, H (t • x) = t^2 * H x
  outer : ∀ x, H x ≤ 1 → ‖x‖ ≤ 2

namespace Shell

def body (S : Shell) := {x | S.H x ≤ 1}

lemma closed (S : Shell) : IsClosed S.body := isClosed_le S.cont continuous_const

lemma inside (S : Shell) {x : E} (hx : S.H x < 1) : x ∈ interior S.body :=
  mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((isOpen_lt S.cont (continuous_const (y := (1 : ℝ)))).mem_nhds hx)
      (fun z h => show S.H z ≤ 1 from le_of_lt h))

lemma zero_inside (S : Shell) : (0 : E) ∈ interior S.body := by
  have he := S.homog 0 le_rfl 0
  rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  exact S.inside (he.trans_lt zero_lt_one)

lemma solid (S : Shell) : IsConvexSolid S.body := by
  refine ⟨?_,(isCompact_closedBall (0 : E) 2).of_isClosed_subset S.closed ?_,
    ⟨0,S.zero_inside⟩⟩
  · simpa [body] using S.cv.convex_le 1
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact S.outer x hx

lemma edge (S : Shell) {x : E} : x ∈ frontier S.body ↔ S.H x = 1 := by
  rw [S.closed.frontier_eq]
  constructor
  · exact fun h => le_antisymm h.1 (le_of_not_gt (fun he => h.2 (S.inside he)))
  · intro hx
    refine ⟨hx.le,?_⟩
    let g : ℝ → E := fun t => t • x
    have hs : MapsTo g (Ioi 1) (S.body)ᶜ := by
      intro t ht
      have h : 1 < t := ht
      change ¬ S.H (t • x) ≤ 1
      rw [S.homog _ (by linarith) x,hx,mul_one]
      nlinarith
    have hc : Continuous g := by unfold g; fun_prop
    have h1 : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by simp [closure_Ioi]
    have hm : g 1 ∈ closure (S.body)ᶜ := hs.closure hc h1
    rw [closure_compl] at hm
    simpa only [g,one_smul,mem_compl_iff] using hm

/-- An outward ray from a strict sublevel point hits the level 1
    exactly once. -/
lemma level_unique (S : Shell) {y v : E} (hy : S.H y < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : S.H (y + a • v) = 1) (hf : S.H (y + b • v) = 1) : a = b := by
  have aux : ∀ r s : ℝ, 0 < r → r < s →
      S.H (y + r • v) = 1 → S.H (y + s • v) = 1 → False := by
    intro r s hr hrs hu hw
    have hfr := S.edge.mpr hu
    rw [S.closed.frontier_eq] at hfr
    have ht : 0 < (s-r)/r := div_pos (sub_pos.mpr hrs) hr
    have hn := beyond S.solid.1 (x := y + r • v) hfr.2 (S.inside hy) ht
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr.ne', add_assoc,
        ← add_smul, show r+(s-r) = s by ring] at hn
    exact hn hw.le
  exact le_antisymm (le_of_not_gt (fun h => aux b a hb h hf he))
    (le_of_not_gt (fun h => aux a b ha h he hf))

lemma level_exists (S : Shell) {y v : E} (hy : S.H y < 1) (hv : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ S.H (y + a • v) = 1 := by
  let b := (3 + ‖y‖) / ‖v‖
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : 0 < b := by unfold b; positivity
  have hbig : 1 < S.H (y + b • v) := by
    by_contra! h
    have h1 := S.outer _ h
    have h2 := norm_sub_le (y + b • v) y
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hb.le] at h2
    have h3 : b * ‖v‖ = 3 + ‖y‖ := div_mul_cancel₀ _ hp.ne'
    linarith
  have hcont : Continuous (fun a : ℝ => S.H (y + a • v)) :=
    S.cont.comp (by fun_prop)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb.le hcont.continuousOn
    (show (1 : ℝ) ∈ Icc (S.H (y + (0:ℝ) • v)) (S.H (y + b • v)) from
      ⟨by simpa using hy.le,hbig.le⟩)
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,he⟩
  intro hr
  subst a
  simp only [zero_smul,add_zero] at he
  exact hy.ne he

def radius (S : Shell) (y v : E) : ℝ :=
  by
    classical
    exact if h : S.H y < 1 ∧ v ≠ 0 then (S.level_exists h.1 h.2).choose else 0

lemma radius_spec (S : Shell) {y v : E} (hy : S.H y < 1) (hv : v ≠ 0) :
    0 < S.radius y v ∧ S.H (y + S.radius y v • v) = 1 := by
  unfold radius
  rw [dif_pos (And.intro hy hv)]
  exact (S.level_exists hy hv).choose_spec

/-- A polynomial choice of rays. This avoids a singular chart at either
    endpoint of the chord and is nonzero for all real parameters. -/
def ray (d u : E) (t : ℝ) : E := t • d + (1-t^2) • u

lemma ray_ne {d u : E} (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0)
    (t : ℝ) : ray d u t ≠ 0 := by
  intro h
  have he := congrArg (inner ℝ d) h
  change inner ℝ d (ray d u t) = inner ℝ d 0 at he
  rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm u d,ho,mul_zero,add_zero,inner_zero_right] at he
  have ht := (mul_eq_zero.mp he).resolve_right (real_inner_self_pos.mpr hd).ne'
  exact hu (by simpa [ray,ht] using h)

def curve (S : Shell) (y d u : E) (t : ℝ) : E :=
  y + S.radius y (ray d u t) • ray d u t

lemma curve_inj (S : Shell) {y d u : E} (hy : S.H y < 1)
    (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    InjOn (S.curve y d u) (Icc (-1) 1) := by
  intro s _ t _ he
  let a := S.radius y (ray d u s)
  let b := S.radius y (ray d u t)
  have ha : 0 < a := (S.radius_spec hy (ray_ne hd hu ho s)).1
  have hb : 0 < b := (S.radius_spec hy (ray_ne hd hu ho t)).1
  have h : a • ray d u s = b • ray d u t := add_left_cancel he
  have h₁ := congrArg (inner ℝ d) h
  have h₂ := congrArg (inner ℝ u) h
  simp only [ray,real_inner_smul_right,inner_add_right,real_inner_comm u d,ho,
    mul_zero,add_zero,zero_add] at h₁ h₂
  rw [← mul_assoc,← mul_assoc] at h₁ h₂
  have hx := mul_right_cancel₀ (real_inner_self_pos.mpr hd).ne' h₁
  have hz := mul_right_cancel₀ (real_inner_self_pos.mpr hu).ne' h₂
  have hprod : a * ((s-t) * (1+s*t)) = 0 := by
    linear_combination (1-t^2) * hx - t * hz
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ha.ne') with hst|hst
  · exact sub_eq_zero.mp hst
  · have hsq : a*s^2 = b*(t*s) := by linear_combination s * hx
    have ht' : t*s = -1 := by linarith
    rw [ht'] at hsq
    nlinarith [mul_nonneg ha.le (sq_nonneg s)]

lemma ray_parameter (x : ℝ) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, t = x * (1-t^2) := by
  let f := fun t : ℝ => t - x * (1-t^2)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f (-1)) (f 1) by norm_num [f])
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,sub_eq_zero.mp he⟩
  · intro e
    rw [← e] at he
    norm_num [f] at he
  · intro e
    rw [e] at he
    norm_num [f] at he

lemma curve_image (S : Shell) {p q u : E} {k : ℝ}
    (hy : S.H (p + k • (q-p)) < 1) (hd : q-p ≠ 0)
    (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0) :
    arc S.body p q u =
      S.curve (p + k • (q-p)) (q-p) u '' Ioo (-1 : ℝ) 1 := by
  have hp : p + k • (q-p) ∈ plane p q u := ⟨k,0,by rw [zero_smul,add_zero]⟩
  rw [arc_eq S.solid (S.inside hy) hp]
  let y := p + k • (q-p)
  let d := q-p
  have pos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1-t^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  ext x
  constructor
  · rintro ⟨hx,a,b,hb,rfl⟩
    obtain ⟨t,ht,he⟩ := ray_parameter ((a-k)/b)
    let r := b/(1-t^2)
    have hr : 0 < r := div_pos hb (pos t ht)
    have hrb : r * (1-t^2) = b := div_mul_cancel₀ _ (pos t ht).ne'
    have hra : r * t = a-k := by
      calc
        r * t = r * ((a-k)/b * (1-t^2)) := congrArg (r * ·) he
        _ = r * (1-t^2) * ((a-k)/b) := by ring
        _ = a-k := by rw [hrb,mul_div_cancel₀ _ hb.ne']
    have eq : y + r • ray d u t = p + a • (q-p) + b • u := by
      rw [ray,smul_add,smul_smul,smul_smul,hra,hrb]
      unfold y d
      module
    have hs := S.radius_spec hy (ray_ne hd hu ho t)
    have hl : S.H (y + r • ray d u t) = 1 := by rw [eq]; exact S.edge.mp hx
    refine ⟨t,ht,?_⟩
    unfold curve
    rw [S.level_unique hy hs.1 hr hs.2 hl]
    exact eq
  · rintro ⟨t,ht,rfl⟩
    have hs := S.radius_spec hy (ray_ne hd hu ho t)
    let r := S.radius y (ray d u t)
    refine ⟨S.edge.mpr hs.2,k+r*t,r*(1-t^2),mul_pos hs.1 (pos t ht),?_⟩
    change y + r • (t • d + (1-t^2) • u) = p + (k+r*t) • d + (r*(1-t^2)) • u
    unfold y d
    module

lemma measure_open_image (g : ℝ → E) (a b : ℝ) :
    Measure.hausdorffMeasure 1 (g '' Ioo a b) =
      Measure.hausdorffMeasure 1 (g '' Icc a b) := by
  let : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure E) :=
    Measure.nullSingletonClass_hausdorff E (zero_lt_one' ℝ)
  refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
  have hs : g '' Icc a b ⊆ g '' Ioo a b ∪ ({g a} ∪ {g b} : Set E) := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with rfl|h
    · exact .inr (.inl rfl)
    rcases ht.2.eq_or_lt with rfl|h'
    · exact .inr (.inr rfl)
    exact .inl ⟨t,⟨h,h'⟩,rfl⟩
  have he := (measure_mono (μ := Measure.hausdorffMeasure 1) hs).trans
    (measure_union_le _ _)
  rw [measure_union_null (measure_singleton _) (measure_singleton _),add_zero] at he
  exact he

/-- The actual open half-section in the problem, in the original ENNReal
    normalization. The parametrization need only be C¹, with no speed bound. -/
lemma length_integral (S : Shell) {p q u : E} {k : ℝ}
    (hy : S.H (p + k • (q-p)) < 1) (hd : q-p ≠ 0)
    (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0)
    (hg : ContDiff ℝ 1 (S.curve (p + k • (q-p)) (q-p) u)) :
    lengthAt S.body (p,q) u = ENNReal.ofReal
      (∫ t in (-1 : ℝ)..1, ‖deriv (S.curve (p + k • (q-p)) (q-p) u) t‖) := by
  obtain ⟨_,hl⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  obtain ⟨hf,hc⟩ := contDiff_one_iff_deriv.mp hg
  change Measure.hausdorffMeasure 1 (arc S.body p q u) = _
  rw [S.curve_image hy hd hu ho,measure_open_image,
    ← pathLen_integral (by norm_num : (-1 : ℝ) ≤ 1) hl (S.curve_inj hy hd hu ho) hf hc,
    pathLen,ENNReal.ofReal_toReal (length_ne_top hl)]

lemma invertible_scalar (L : ℝ →L[ℝ] ℝ) (h : 0 < L 1) : L.IsInvertible := by
  have he (r : ℝ) : L r = r * L 1 := by
    simpa only [smul_eq_mul,mul_one] using L.map_smul r (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro r
    change L ((L 1)⁻¹ * r) = r
    rw [he,mul_comm,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  · apply ContinuousLinearMap.ext
    intro r
    change (L 1)⁻¹ * L r = r
    rw [he r,mul_comm r,inv_mul_cancel_left₀ h.ne']

lemma along (S : Shell) (y v : E) :
    ConvexOn ℝ univ (fun r : ℝ => S.H (y + r • v)) := by
  refine ⟨convex_univ,?_⟩
  intro r _ s _ a b ha hb hab
  have he : y + (a • r + b • s) • v = a • (y + r • v) + b • (y + s • v) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,add_smul,
      smul_smul,smul_smul]
    rfl
  dsimp only
  rw [he]
  exact S.cv.2 (mem_univ _) (mem_univ _) ha hb hab

open scoped ContDiff

/-- A convex level set crosses every ray from a strict sublevel
    transversely. The auxiliary parameters can vary in a Banach space. -/
lemma radius_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {n : ℕ∞ω} (hn : n ≠ 0) (S : X → Shell) (y v : X → E) (x : X)
    (h : ∀ᶠ w in 𝓝 x, (S w).H (y w) < 1 ∧ v w ≠ 0)
    (hf : ContDiffAt ℝ n (fun z : X × ℝ => (S z.1).H (y z.1 + z.2 • v z.1))
      (x,(S x).radius (y x) (v x))) :
    ContDiffAt ℝ n (fun w => (S w).radius (y w) (v w)) x := by
  let f : X × ℝ → ℝ := fun z => (S z.1).H (y z.1 + z.2 • v z.1)
  let r := (S x).radius (y x) (v x)
  obtain ⟨hy,hv⟩ := h.self_of_nhds
  have hr : 0 < r ∧ f (x,r) = 1 := (S x).radius_spec hy hv
  let L := fderiv ℝ f (x,r) ∘L ContinuousLinearMap.inr ℝ X ℝ
  have hd : HasDerivAt (fun t : ℝ => (S x).H (y x + t • v x)) (L 1) r :=
    (hf.differentiableAt hn).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r x).prodMk (hasDerivAt_id' r))
  have hl := ((S x).along (y x) (v x)).slope_le_of_hasDerivAt
    (mem_univ _) (mem_univ _) hr.1 hd
  have hi : L.IsInvertible := by
    apply invertible_scalar
    refine lt_of_lt_of_le ?_ hl
    rw [slope_def_field,zero_smul,add_zero,sub_zero]
    exact div_pos (sub_pos.mpr (hy.trans_eq hr.2.symm)) hr.1
  have hg := hf.contDiffAt_implicitFunction hn hi
  have hg₀ : 0 < hf.implicitFunction hn hi x := by
    exact hr.1.trans_eq (hf.implicitFunction_apply_self hn hi).symm
  apply hg.congr_of_eventuallyEq
  filter_upwards [h,hf.eventually_apply_implicitFunction hn hi,
    hg.continuousAt.eventually (eventually_gt_nhds hg₀)] with w hw he hp
  have hw' := (S w).radius_spec hw.1 hw.2
  exact (S w).level_unique hw.1 hw'.1 hp hw'.2 (he.trans hr.2)

lemma curve_smooth (S : Shell) {y d u : E} (hy : S.H y < 1)
    (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0)
    {n : ℕ∞ω} (hn : n ≠ 0) (hf : ∀ x, S.H x = 1 → ContDiffAt ℝ n S.H x) :
    ContDiff ℝ n (S.curve y d u) := by
  have hv : ContDiff ℝ n (ray d u) := by unfold ray; fun_prop
  have hr : ContDiff ℝ n (fun t : ℝ => S.radius y (ray d u t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    apply radius_smooth hn (fun _ => S) (fun _ => y) (ray d u) t
      (Eventually.of_forall fun s => ⟨hy,ray_ne hd hu ho s⟩)
    let g : ℝ × ℝ → E := fun z => y + z.2 • ray d u z.1
    have hg : ContDiff ℝ n g := by unfold g; fun_prop
    exact (hf _ (S.radius_spec hy (ray_ne hd hu ho t)).2).comp
      (f := g) (t,S.radius y (ray d u t)) hg.contDiffAt
  exact contDiff_const.add (hr.smul hv)

lemma boundary_closed (S : Controls → Shell)
    (hc : Continuous (fun p : Controls × E => (S p.1).H p.2))
    (K : Set Endpoints) :
    IsClosed {w : Controls × K |
      w.2.val.1 ∈ frontier (S w.1).body ∧ w.2.val.2 ∈ frontier (S w.1).body} := by
  simp only [edge]
  have ha : Continuous (fun w : Controls × K => (w.1,w.2.val.1)) := by fun_prop
  have hb : Continuous (fun w : Controls × K => (w.1,w.2.val.2)) := by fun_prop
  exact (isClosed_eq (hc.comp ha) (continuous_const (y := (1 : ℝ)))).inter
    (isClosed_eq (hc.comp hb) (continuous_const (y := (1 : ℝ))))

section Family

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Only the level set itself needs joint differentiability. In particular
    no regularity of the homogeneous equation at the origin is required. -/
structure Smooth (S : X → Shell) : Prop where
  cont : Continuous (fun p : X × E => (S p.1).H p.2)
  edge : ∀ p : X × E, (S p.1).H p.2 = 1 →
    ContDiffAt ℝ 1 (fun z : X × E => (S z.1).H z.2) p

variable {S : X → Shell}

abbrev Frame (X : Type) := X × E × E × E

def sweep (S : X → Shell) (z : Frame X × ℝ) : E :=
  (S z.1.1).curve z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2

lemma Smooth.sweep (h : Smooth S) (x : X) (y d u : E) (t : ℝ)
    (hy : (S x).H y < 1) (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    ContDiffAt ℝ 1 (Shell.sweep S) ((x,y,d,u),t) := by
  let a : Frame X × ℝ → X := fun z => z.1.1
  let b : Frame X × ℝ → E := fun z => z.1.2.1
  let v : Frame X × ℝ → E := fun z => ray z.1.2.2.1 z.1.2.2.2 z.2
  let p : Frame X × ℝ := ((x,y,d,u),t)
  have ha : ContDiff ℝ 1 a := by unfold a; fun_prop
  have hb : ContDiff ℝ 1 b := by unfold b; fun_prop
  have hv : ContDiff ℝ 1 v := by unfold v ray; fun_prop
  have hr : ContDiffAt ℝ 1 (fun z => (S (a z)).radius (b z) (v z)) p := by
    apply radius_smooth one_ne_zero (S ∘ a) b v p
    · have hc : Continuous (fun z => (S (a z)).H (b z)) :=
        h.cont.comp (ha.continuous.prodMk hb.continuous)
      have hp : (S (a p)).H (b p) < 1 := hy
      have hn : v p ≠ 0 := ray_ne hd hu ho t
      exact (hc.continuousAt.eventually (eventually_lt_nhds hp)).and
        (hv.continuous.continuousAt.eventually_ne hn)
    · let g : (Frame X × ℝ) × ℝ → X × E := fun z =>
        (a z.1,b z.1 + z.2 • v z.1)
      let q := (p,(S x).radius y (v p))
      have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
      have he := (S x).radius_spec hy (ray_ne hd hu ho t)
      exact (h.edge (g q) he.2).comp q hg.contDiffAt
  exact hb.contDiffAt.add (hr.smul hv.contDiffAt)

lemma Smooth.speed (h : Smooth S) (x : X) (y d u : E) (t : ℝ)
    (hy : (S x).H y < 1) (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    deriv ((S x).curve y d u) t =
      fderiv ℝ (Shell.sweep S) ((x,y,d,u),t) (0,1) := by
  have hf := (h.sweep x y d u t hy hd hu ho).differentiableAt one_ne_zero
  exact (hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t ((x,y,d,u) : Frame X)).prodMk (hasDerivAt_id' t))).deriv

lemma Smooth.length {Y : Type} [TopologicalSpace Y] (h : Smooth S)
    {a : Y → X} {z : Y → Endpoints} {k : Y → ℝ} {u : Y → E}
    (ha : Continuous a) (hz : Continuous z) (hk : Continuous k) (hu : Continuous u)
    (hy : ∀ w, (S (a w)).H ((z w).1 + k w • ((z w).2 - (z w).1)) < 1)
    (hd : ∀ w, (z w).2 - (z w).1 ≠ 0) (hn : ∀ w, u w ≠ 0)
    (ho : ∀ w, inner ℝ (u w) ((z w).2 - (z w).1) = 0) :
    Continuous (fun w => lengthAt (S (a w)).body (z w) (u w)) := by
  let d := fun w => (z w).2 - (z w).1
  let y := fun w => (z w).1 + k w • d w
  let F : Y × ℝ → Frame X × ℝ := fun w => ((a w.1,y w.1,d w.1,u w.1),w.2)
  have hF : Continuous F := by unfold F y d; fun_prop
  let speed := fun w : Y => fun t : ℝ =>
    ‖fderiv ℝ (Shell.sweep S) (F (w,t)) (0,1)‖
  have hs : Continuous (Function.uncurry speed) := by
    have hc : Continuous (fun w => fderiv ℝ (Shell.sweep S) (F w)) := by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨w,t⟩
      have ht : ContDiffAt ℝ 1 (Shell.sweep S) (F (w,t)) :=
        h.sweep _ _ _ _ _ (hy w) (hd w) (hn w) (ho w)
      exact (ht.continuousAt_fderiv one_ne_zero).comp hF.continuousAt
    exact (hc.clm_apply (continuous_const (y := ((0,1) : Frame X × ℝ)))).norm
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := speed) hs (-1) 1
  refine (ENNReal.continuous_ofReal.comp hc).congr ?_
  intro w
  have hj : ∀ e, (S (a w)).H e = 1 → ContDiffAt ℝ 1 (S (a w)).H e := by
    intro e he
    exact (h.edge (a w,e) he).comp (f := fun p => (a w,p)) e
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg := (S (a w)).curve_smooth (hy w) (hd w) (hn w) (ho w) one_ne_zero hj
  have hl := (S (a w)).length_integral (hy w) (hd w) (hn w) (ho w) hg
  have he : speed w = fun t => ‖deriv ((S (a w)).curve (y w) (d w) (u w)) t‖ := by
    funext t
    rw [h.speed _ _ _ _ _ (hy w) (hd w) (hn w) (ho w)]
  change ENNReal.ofReal (∫ t in (-1 : ℝ)..1, speed w t) = _
  rw [he]
  exact hl.symm

lemma Smooth.regular (h : Smooth S) {a : Controls → X} (ha : Continuous a)
    {K : Set Endpoints} (k : K → ℝ) (hk : Continuous k)
    (hd : ∀ z ∈ K, z.1 ≠ z.2)
    (hy : ∀ (b : Controls) (z : K), (S (a b)).H
      (z.val.1 + k z • (z.val.2 - z.val.1)) < 1) :
    Regular (fun b => (S (a b)).body) K := by
  refine ⟨hd,boundary_closed (S ∘ a) ?_ K,?_⟩
  · exact h.cont.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  intro w u hn ho
  let z := fun p : Controls × K => p.2.val
  have hz : Continuous z := by unfold z; fun_prop
  have hd' (p : Controls × K) : (z p).2 - (z p).1 ≠ 0 :=
    sub_ne_zero.mpr (hd _ p.2.property).symm
  let v := fun p => proj (z p) u
  have hv : Continuous v := by
    unfold v proj
    have he (p : Controls × K) :
        inner ℝ ((z p).2 - (z p).1) ((z p).2 - (z p).1) ≠ 0 :=
      (real_inner_self_pos.mpr (hd' p)).ne'
    have hc := hz.snd.sub hz.fst
    exact continuous_const.sub (((continuous_const.inner hc).div
      (hc.inner hc) he).smul hc)
  have hn' : v w ≠ 0 := by
    change proj w.2.val u ≠ 0
    rwa [proj_eq (z := w.2.val) ho]
  have aux (f : Controls × K → E) (hf : Continuous f) (hnf : f w ≠ 0)
      (hp : ∀ p, inner ℝ (f p) ((z p).2 - (z p).1) = 0) :
      ContinuousAt (fun p => lengthAt (S (a p.1)).body (z p) (f p)) w := by
    let V := {p | f p ≠ 0}
    have hv' : V ∈ 𝓝 w := hf.continuousAt.eventually_ne hnf
    apply ContinuousWithinAt.continuousAt _ hv'
    apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show w ∈ V from hnf)).mpr
    have he : Continuous (fun p : V => lengthAt (S (a p.val.1)).body (z p.val) (f p.val)) :=
      h.length (ha.comp (continuous_fst.comp continuous_subtype_val))
        (hz.comp continuous_subtype_val) (hk.comp (continuous_snd.comp continuous_subtype_val))
        (hf.comp continuous_subtype_val) (fun p => hy _ _) (fun p => hd' p.val)
        (fun p => p.property) (fun p => hp p.val)
    exact he.continuousAt
  exact ⟨aux v hv hn' (fun p => proj_perp (z p) u),
    aux (fun p => -v p) hv.neg (neg_ne_zero.mpr hn') (fun p => by
      rw [inner_neg_left,show inner ℝ (v p) ((z p).2 - (z p).1) = 0 from proj_perp _ _,neg_zero])⟩

end Family

end Shell

lemma half_iff {p q u x : E} (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0) :
    x ∈ halfPlane p q u ↔ x ∈ plane p q u ∧ 0 < inner ℝ u (x-p) := by
  have he (s t : ℝ) : inner ℝ u (p + s • (q-p) + t • u - p) = t * inner ℝ u u := by
    rw [add_assoc,add_sub_cancel_left,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,ho,mul_zero,zero_add]
  constructor
  · rintro ⟨s,t,ht,rfl⟩
    refine ⟨⟨s,t,rfl⟩,?_⟩
    rw [he]
    exact mul_pos ht (real_inner_self_pos.mpr hu)
  · rintro ⟨⟨s,t,rfl⟩,h⟩
    rw [he] at h
    exact ⟨s,t,pos_of_mul_pos_left h (real_inner_self_pos.mpr hu).le,rfl⟩

/-- Every neighborhood of the initial point contains a compact piece of
    the open arc with positive one-dimensional Hausdorff measure. -/
lemma piece_near {g : ℝ → E} (hg : Continuous g) (hi : InjOn g (Icc (-1) 1))
    {V : Set E} (hV : V ∈ 𝓝 (g (-1))) :
    ∃ B ⊆ g '' Ioo (-1 : ℝ) 1, B ⊆ V ∧ MeasurableSet B ∧
      0 < Measure.hausdorffMeasure 1 B := by
  have hp : g ⁻¹' V ∈ 𝓝[≥] (-1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds hV)
  obtain ⟨c,hc,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hp
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hc (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have h₁ : Icc a b ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt (lt_min_iff.mp hb').2⟩
  have h₂ : Icc a b ⊆ Icc (-1 : ℝ) 1 := h₁.trans Ioo_subset_Icc_self
  have hne : g a ≠ g b := fun h => hab.ne
    (hi (h₂ (left_mem_Icc.mpr hab.le)) (h₂ (right_mem_Icc.mpr hab.le)) h)
  refine ⟨_,image_mono h₁,?_,(isCompact_Icc.image hg).measurableSet,
    (ENNReal.ofReal_pos.mpr (dist_pos.mpr hne)).trans_le (length_lower hab.le hg.continuousOn)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hs ⟨ha.le.trans ht.1,ht.2.trans (lt_min_iff.mp hb').1.le⟩

/-- If the center of a symmetric section is strictly on the positive
    side, the reflected negative arc leaves a positive-length gap. -/
lemma Shell.symmetry_le (S : Shell) {p q u c : E} {k : ℝ}
    (h : IsSpecialChord S.body p q) (hy : S.H (p + k • (q-p)) < 1)
    (hf : ∀ x, S.H x = 1 → ContDiffAt ℝ 1 S.H x)
    (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0)
    (hr : ∀ x ∈ sectionBoundary S.body p q u, c - x + c ∈ sectionBoundary S.body p q u) :
    inner ℝ u (c-p) ≤ 0 := by
  by_contra! hc
  let g := S.curve (p + k • (q-p)) (q-p) u
  have hd := sub_ne_zero.mpr h.2.2.1.symm
  have hg : ContDiff ℝ 1 g := S.curve_smooth hy hd hu ho one_ne_zero hf
  have hi : InjOn g (Icc (-1) 1) := S.curve_inj hy hd hu ho
  let V := {x : E | inner ℝ u (x-p) < inner ℝ u (c-p)}
  have hv : V ∈ 𝓝 (g (-1)) := by
    have ha : Continuous (fun x : E => inner ℝ u (x-p)) := by fun_prop
    apply (isOpen_lt ha continuous_const).mem_nhds
    have he : inner ℝ u (g (-1) - p) = 0 := by
      have hr : Shell.ray (q-p) u (-1) = (-1 : ℝ) • (q-p) := by
        norm_num [Shell.ray]
      unfold g Shell.curve
      rw [hr,inner_sub_right,inner_add_right,inner_add_right,real_inner_smul_right,
        real_inner_smul_right,real_inner_smul_right,ho]
      ring
    exact he.trans_lt hc
  obtain ⟨B,hB,hV,hm,hpos⟩ := piece_near hg.continuous hi hv
  have hposarc : arc S.body p q u = g '' Ioo (-1 : ℝ) 1 := S.curve_image hy hd hu ho
  rw [← hposarc] at hB
  let R := AffineIsometryEquiv.pointReflection ℝ c
  have hs : ∀ x ∈ arc S.body p q (-u), R x ∈ arc S.body p q u ∧ R x ∉ V := by
    rintro x ⟨hx,hn⟩
    rw [section_neg] at hx
    have hrx : R x ∈ sectionBoundary S.body p q u := hr x hx
    have hl := ((half_iff (neg_ne_zero.mpr hu) (by rw [inner_neg_left,ho,neg_zero])).mp hn).2
    rw [inner_neg_left] at hl
    have hh : inner ℝ u (c-p) < inner ℝ u (R x-p) := by
      change inner ℝ u (c-p) < inner ℝ u (c-x+c-p)
      simp only [inner_add_right,inner_sub_right] at hl hc ⊢
      linarith
    exact ⟨⟨hrx,(half_iff hu ho).mpr ⟨hrx.1.2,hc.trans hh⟩⟩,not_lt.mpr hh.le⟩
  have hdis : Disjoint (R '' arc S.body p q (-u)) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hb
    exact (hs x hx).2 (hV hb)
  have hsub : R '' arc S.body p q (-u) ∪ B ⊆ arc S.body p q u :=
    union_subset (show MapsTo R (arc S.body p q (-u)) (arc S.body p q u)
      from fun x hx => (hs x hx).1).image_subset hB
  have he := measure_mono (μ := Measure.hausdorffMeasure 1) hsub
  rw [measure_union hdis hm,R.isometry.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ)),
    ← ((special_iff _ _ _).mp h).2.2.2 u hu ho] at he
  have hfin : Measure.hausdorffMeasure 1 (arc S.body p q u) ≠ ∞ := by
    change lengthAt S.body (p,q) u ≠ ∞
    rw [S.length_integral hy hd hu ho hg]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.lt_add_right hfin hpos.ne').not_ge he

lemma Shell.symmetry_center (S : Shell) {p q u c : E} {k : ℝ}
    (h : IsSpecialChord S.body p q) (hy : S.H (p + k • (q-p)) < 1)
    (hf : ∀ x, S.H x = 1 → ContDiffAt ℝ 1 S.H x)
    (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0)
    (hr : ∀ x ∈ sectionBoundary S.body p q u, c - x + c ∈ sectionBoundary S.body p q u) :
    inner ℝ u (c-p) = 0 := by
  have ha := S.symmetry_le h hy hf hu ho hr
  have hb := S.symmetry_le (c := c) h hy hf (neg_ne_zero.mpr hu)
    (by rw [inner_neg_left,ho,neg_zero]) (by simpa only [section_neg] using hr)
  rw [inner_neg_left] at hb
  linarith

lemma Shell.round_perp (S : Shell) {p q u : E} {k : ℝ}
    (h : IsSpecialChord S.body p q) (hy : S.H (p + k • (q-p)) < 1)
    (hf : ∀ x, S.H x = 1 → ContDiffAt ℝ 1 S.H x)
    (hu : u ≠ 0) (ho : inner ℝ u (q-p) = 0)
    (hr : ∀ x ∈ plane p q u, S.H x = 1 ↔ ‖x‖ ^ 2 = 1) :
    inner ℝ u p = 0 := by
  let d := q-p
  let y := proj (p,q) p
  let c := proj (0,u) y
  have hc : c ∈ plane p q u := by
    refine ⟨-(inner ℝ p d / inner ℝ d d),-(inner ℝ y u / inner ℝ u u),?_⟩
    simp only [c,y,proj,d,sub_zero,neg_smul]
    simp only [sub_eq_add_neg]
  have hcu : inner ℝ c u = 0 := by
    simpa only [sub_zero] using proj_perp (0,u) y
  have hcd : inner ℝ c d = 0 := by
    have he : inner ℝ y d = 0 := proj_perp (p,q) p
    change inner ℝ (y - (inner ℝ y (u-0) / inner ℝ (u-0) (u-0)) • (u-0)) d = 0
    rw [sub_zero,inner_sub_left,real_inner_smul_left,show inner ℝ u d = 0 from ho,
      mul_zero,sub_zero,he]
  have constant (x : E) (hx : x ∈ plane p q u) : inner ℝ c x = inner ℝ c p := by
    obtain ⟨r,s,rfl⟩ := hx
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      hcu,show inner ℝ c (q-p) = 0 from hcd,mul_zero,mul_zero,add_zero,add_zero]
  have hp : p + k • (q-p) ∈ plane p q u := ⟨k,0,by rw [zero_smul,add_zero]⟩
  have he : inner ℝ u (c-p) = 0 := by
    apply S.symmetry_center h hy hf hu ho
    rw [section_eq S.solid (S.inside hy) hp]
    rintro x ⟨hx,hx'⟩
    have hm : c - x + c ∈ plane p q u := by
      have hm := plane_extend hc hx' 1
      rw [one_smul,add_comm] at hm
      exact hm
    refine ⟨S.edge.mpr ((hr _ hm).mpr ?_),hm⟩
    have hh := (hr x hx').mp (S.edge.mp hx)
    have hc' : inner ℝ c c = inner ℝ c x := (constant c hc).trans (constant x hx').symm
    rw [← real_inner_self_eq_norm_sq] at hh ⊢
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_comm c x,hc',hh]
    ring
  rw [inner_sub_right,real_inner_comm c u,hcu,zero_sub,neg_eq_zero] at he
  exact he

def changeBlock (v : Controls) (k : ℕ) (a : Param) : Controls :=
  Function.update v k a

lemma block_continuous (v : Controls) (k : ℕ) : Continuous (changeBlock v k) :=
  continuous_const.update k continuous_id

lemma block_open {U : Set Controls} (hU : IsOpen U) {v : Controls} (hv : v ∈ U) (k : ℕ) :
    ∃ W : Set Param, IsOpen W ∧ W.Nonempty ∧ MapsTo (changeBlock v k) W U ∧
      ∀ a ∈ W, ∀ i, a i ∈ Metric.ball (v k i) 1 := by
  let W := (changeBlock v k ⁻¹' U) ∩ Metric.ball (v k) 1
  refine ⟨W, (hU.preimage (block_continuous v k)).inter Metric.isOpen_ball,
    ⟨v k,?_,Metric.mem_ball_self zero_lt_one⟩,fun a ha => ha.1,?_⟩
  · change Function.update v k (v k) ∈ U
    rwa [Function.update_eq_self]
  · intro a ha i
    exact Metric.mem_ball.mpr ((dist_le_pi_dist a (v k) i).trans_lt (Metric.mem_ball.mp ha.2))

structure Block (C : Controls → Set E) (K : Set Endpoints) (k : ℕ) (v : Controls) where
  u : Fin 7 → Endpoints → E
  nz : ∀ i z, z ∈ K → u i z ≠ 0
  perp : ∀ i z, z ∈ K → inner ℝ (u i z) (z.2-z.1) = 0
  value : Fin 7 → Endpoints → ℝ → ℝ
  sep : ∀ i z, z ∈ K → ∀ a : Param,
    diff (C (changeBlock v k a)) z (u i z) = value i z (a i)
  c : ℝ
  pos : 0 < c
  grow : ∀ i z, z ∈ K → ∀ a ∈ Metric.ball (v k i) 1, ∀ b ∈ Metric.ball (v k i) 1,
    dist a b ≤ c⁻¹ * dist (value i z a) (value i z b)
  M : ℝ≥0
  move : ∀ i x, x ∈ K → ∀ y ∈ K, ∀ t ∈ Metric.ball (v k i) 1,
    dist (value i x t) (value i y t) ≤ M * dist x y

def speedIntegral (f : ℝ → E) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ‖deriv f t‖

/-- Data of one varying side and an unchanged opposite side in a
    transverse test. The variable s is the scalar control, t is the ray
    parameter. Both paths may depend on the candidate line z. -/
structure ArcTest (K : Set Endpoints) (b : ℝ) where
  P : (Endpoints × ℝ) × ℝ → E
  N : Endpoints × ℝ → E
  smoothP : ∀ z ∈ K, ∀ s t, ContDiffAt ℝ 2 P ((z,s),t)
  smoothN : ∀ z ∈ K, ∀ t, ContDiffAt ℝ 2 N (z,t)
  ends : ∀ z ∈ K, ∀ s r, P ((z,r),-1) = P ((z,s),-1) ∧ P ((z,r),1) = P ((z,s),1)
  w : ℝ → ℝ
  cont : Continuous w
  mass : 0 < ∫ t in (-1 : ℝ)..1, w t
  gain : ∀ z ∈ K, ∀ s ∈ Metric.ball b 1, ∀ r ∈ Metric.ball b 1, s ≤ r →
    ∃ T : ℝ → E, ContDiff ℝ 1 T ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖T t‖ = 1 ∧
      inner ℝ (T t) (deriv (fun u => P ((z,s),u)) t) = ‖deriv (fun u => P ((z,s),u)) t‖ ∧
      (r-s) * w t ≤ -inner ℝ (deriv T t) (P ((z,r),t) - P ((z,s),t))

namespace ArcTest

open scoped ContDiff

variable {K : Set Endpoints} {b : ℝ}

def value (A : ArcTest K b) (z : Endpoints) (s : ℝ) :=
  speedIntegral (fun t => A.P ((z,s),t)) - speedIntegral (fun t => A.N (z,t))

def c (A : ArcTest K b) : ℝ := ∫ t in (-1 : ℝ)..1, A.w t

lemma change (A : ArcTest K b) (z : Endpoints) (hz : z ∈ K)
    (s : ℝ) (hs : s ∈ Metric.ball b 1) (r : ℝ) (hr : r ∈ Metric.ball b 1)
    (hsr : s ≤ r) : A.c * (r-s) ≤ A.value z r - A.value z s := by
  have hp (a : ℝ) : ContDiff ℝ 1 (fun t => A.P ((z,a),t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((A.smoothP z hz a t).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
      (f := fun t => ((z,a),t)) t (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨T,hT,h⟩ := A.gain z hz s hs r hr hsr
  obtain ⟨h₁,h₂⟩ := A.ends z hz s r
  have he := length_gain (by norm_num : (-1 : ℝ) ≤ 1) (hp s) (hp r) hT h₁ h₂
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.1)
    (fun t => (r-s) * A.w t) (continuous_const.mul A.cont) (fun t ht => (h t ht).2.2)
  rw [intervalIntegral.integral_const_mul] at he
  rw [value,value,sub_sub_sub_cancel_right,mul_comm]
  exact he

lemma motion (A : ArcTest K b) (hk : IsCompact K) :
    ∃ M : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ∀ s ∈ Metric.ball b 1,
      dist (A.value x s) (A.value y s) ≤ M * dist x y := by
  obtain ⟨L,hL⟩ := speed_lipschitz (g := A.P) (hk.prod (isCompact_closedBall b 1))
    (fun p hp => A.smoothP p.1 hp.1 p.2)
  obtain ⟨M,hM⟩ := speed_lipschitz hk A.smoothN
  refine ⟨L+M,?_⟩
  intro x hx y hy s hs
  have hp : LipschitzOnWith L (fun z => speedIntegral (fun t => A.P ((z,s),t))) K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p h₁ q h₂
    have ht := Metric.ball_subset_closedBall hs
    have he := lipschitzOnWith_iff_dist_le_mul.mp hL (p,s) ⟨h₁,ht⟩ (q,s) ⟨h₂,ht⟩
    rw [Prod.dist_eq (x := (p,s)) (y := (q,s))] at he
    simp only [dist_self,max_eq_left dist_nonneg] at he
    exact he
  exact lipschitzOnWith_iff_dist_le_mul.mp (hp.sub hM) x hx y hy

end ArcTest

lemma block_of_arcs {C : Controls → Set E} {K : Set Endpoints} (hK : IsCompact K)
    (k : ℕ) (v : Controls) (u : Fin 7 → Endpoints → E)
    (hn : ∀ i z, z ∈ K → u i z ≠ 0)
    (ho : ∀ i z, z ∈ K → inner ℝ (u i z) (z.2-z.1) = 0)
    (A : ∀ i, ArcTest K (v k i))
    (he : ∀ i z, z ∈ K → ∀ a : Param,
      diff (C (changeBlock v k a)) z (u i z) = (A i).value z (a i)) :
    Nonempty (Block C K k v) := by
  choose M hM using fun i => (A i).motion hK
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun i => (A i).c) Finset.univ_nonempty
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_max_image M Finset.univ_nonempty
  refine ⟨⟨u,hn,ho,(fun i => (A i).value),he,(A j).c,(A j).mass,?_,M l,?_⟩⟩
  · intro i z hz a ha b hb
    have aux (s : ℝ) (hs : s ∈ Metric.ball (v k i) 1)
        (r : ℝ) (hr : r ∈ Metric.ball (v k i) 1) (h : s ≤ r) :
        dist r s ≤ (A j).c⁻¹ * dist ((A i).value z r) ((A i).value z s) := by
      rw [le_inv_mul_iff₀ (show 0 < (A j).c from (A j).mass),Real.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (sub_nonneg.mpr h)).trans
        (((A i).change z hz s hs r hr h).trans (le_abs_self _))
    rcases le_total b a with h|h
    · exact aux b hb a ha h
    · rw [dist_comm,dist_comm ((A i).value z a)]
      exact aux a ha b hb h
  · intro i x hx y hy s hs
    exact (hM i x hx y hy s hs).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hl i (Finset.mem_univ _))) dist_nonneg)

lemma vary_blocks {C : Controls → Set E} {K : Set Endpoints} {k : ℕ}
    (hb : ∀ v, Nonempty (Block C K k v)) : CanVary C K := by
  apply canVary_of_tests
  intro U hU hn
  obtain ⟨v,hv⟩ := hn
  obtain ⟨W,ho,hw,hm,hr⟩ := block_open hU hv k
  obtain ⟨B⟩ := hb v
  refine ⟨⟨changeBlock v k,W,ho,hw,hm,B.u,B.nz,B.perp,⟨B.c⁻¹,(inv_pos.mpr B.pos).le⟩,
    B.M,?_,?_⟩⟩
  · intro i z hz a ha b hbw
    rw [B.sep i z hz a,B.sep i z hz b]
    exact B.grow i z hz _ (hr a ha i) _ (hr b hbw i)
  · intro i x hx y hy b hbw
    rw [B.sep i x hx b,B.sep i y hy b]
    exact B.move i x hx y hy _ (hr b hbw i)

lemma dense_avoid {X : Type} [TopologicalSpace X] {C : X → Set E} {K : Set Endpoints}
    (h : CanVary C K) : Dense (bad C K)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU hn
  obtain ⟨f,W,L,hW,hne,hf,hl⟩ := h U hU hn
  let R : Endpoints → Param → Prop := fun z a => z ∈ K ∧ a ∈ W ∧ hit C (f a) z
  obtain ⟨a,ha,havoid⟩ := escape_graph W hW hne R L (by
    rintro x y a b ⟨hx,ha1,h1⟩ ⟨hy,hb,h2⟩
    exact hl x hx y hy a ha1 b hb h1 h2)
  refine ⟨f a,hf ha,?_⟩
  rintro ⟨z,hz,hh⟩
  exact havoid z ⟨hz,ha,hh⟩

/- Coplanarity tests for the images of a small patch. Work with
   unnormalized rays (a,b,t) in a product of azimuth and height sets. -/
namespace Rays

def triple (x y z a b t p q r : ℝ) : ℝ :=
  z*(a*q-b*p) - t*(x*q-y*p) + r*(x*b-y*a)

structure Patch where
  U : Set (ℝ × ℝ)
  T : Set ℝ
  basis : ∃ a ∈ U, ∃ b ∈ U, a.1*b.2-a.2*b.1 ≠ 0
  levels : ∃ r ∈ T, ∃ s ∈ T, ∃ t ∈ T, r ≠ s ∧ r ≠ t ∧ s ≠ t

lemma Patch.linear (P : Patch) {p q : ℝ} (h : ∀ a ∈ P.U, p*a.1 + q*a.2 = 0) :
    p = 0 ∧ q = 0 := by
  obtain ⟨a,ha,b,hb,hne⟩ := P.basis
  constructor
  · refine (mul_eq_zero.mp (show (a.1*b.2-a.2*b.1)*p = 0 from ?_)).resolve_left hne
    linear_combination b.2 * h a ha - a.2 * h b hb
  · refine (mul_eq_zero.mp (show (a.1*b.2-a.2*b.1)*q = 0 from ?_)).resolve_left hne
    linear_combination a.1 * h b hb - b.1 * h a ha

lemma Patch.affine (P : Patch) {A B : ℝ} (h : ∀ t ∈ P.T, A + t*B = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨r,hr,s,hs,_,_,hne,_⟩ := P.levels
  have hb : B = 0 := by
    refine (mul_eq_zero.mp (show (r-s)*B = 0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
    linear_combination h r hr - h s hs
  exact ⟨by simpa [hb] using h r hr,hb⟩

lemma Patch.constant (P : Patch) {A B C : ℝ}
    (h : ∀ t ∈ P.T, A + t*B + t^2*C = 0) : A = 0 := by
  obtain ⟨r,hr,s,hs,t,ht,e1,e2,e3⟩ := P.levels
  have hn : (r-s)*(r-t)*(s-t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr e1) (sub_ne_zero.mpr e2)) (sub_ne_zero.mpr e3)
  refine (mul_eq_zero.mp (show (r-s)*(r-t)*(s-t)*A = 0 from ?_)).resolve_left hn
  linear_combination s*t*(s-t) * h r hr - r*t*(r-t) * h s hs + r*s*(r-s) * h t ht

lemma rotation (P : Patch) {x y z c s : ℝ} (hs : s ≠ 0)
    (h : ∀ a ∈ P.U, ∀ t ∈ P.T,
      triple x y z a.1 a.2 t (c*a.1-s*a.2) (s*a.1+c*a.2) t = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have he (a : ℝ × ℝ) (ha : a ∈ P.U) :
      z*s*(a.1^2+a.2^2) = 0 ∧
      (-s*x+(c-1)*y)*a.1 + ((1-c)*x-s*y)*a.2 = 0 := by
    apply P.affine
    intro t ht
    have ht' := h a ha t ht
    unfold triple at ht'
    linear_combination ht'
  obtain ⟨hx,hy⟩ := P.linear (fun a ha => (he a ha).2)
  have hn : (c-1)^2+s^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hs, sq_nonneg (c-1)]
  refine ⟨?_,?_,?_⟩
  · refine (mul_eq_zero.mp (show ((c-1)^2+s^2)*x = 0 from ?_)).resolve_left hn
    linear_combination -s * hx - (c-1) * hy
  · refine (mul_eq_zero.mp (show ((c-1)^2+s^2)*y = 0 from ?_)).resolve_left hn
    linear_combination (c-1) * hx - s * hy
  · obtain ⟨a,ha,b,_,hab⟩ := P.basis
    have hn' : a.1^2+a.2^2 ≠ 0 := by
      intro hh
      have hz₁ : a.1 = 0 := by nlinarith [sq_nonneg a.2]
      have hz₂ : a.2 = 0 := by nlinarith [sq_nonneg a.1]
      exact hab (by rw [hz₁,hz₂]; ring)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (he a ha).1).resolve_right hn')).resolve_right hs

lemma halfTurn (P : Patch) {x y z c s : ℝ}
    (ha : ∃ a ∈ P.U, s*(a.1^2-a.2^2)-2*c*a.1*a.2 ≠ 0)
    (h : ∀ a ∈ P.U, ∀ t ∈ P.T,
      triple x y z a.1 a.2 t (c*a.1+s*a.2) (s*a.1-c*a.2) (-t) = 0) :
    c*x+s*y = x ∧ s*x-c*y = y ∧ z = 0 := by
  have he (a : ℝ × ℝ) (hu : a ∈ P.U) :
      z*(s*(a.1^2-a.2^2)-2*c*a.1*a.2) = 0 ∧
      (-s*x+(c+1)*y)*a.1 + ((c-1)*x+s*y)*a.2 = 0 := by
    apply P.affine
    intro t ht
    have ht' := h a hu t ht
    unfold triple at ht'
    linear_combination ht'
  obtain ⟨hx,hy⟩ := P.linear (fun a hu => (he a hu).2)
  obtain ⟨a,hu,hn⟩ := ha
  exact ⟨by linarith,by linarith,(mul_eq_zero.mp (he a hu).1).resolve_right hn⟩

lemma meridianCopy (P : Patch) {x y z σ : ℝ} (hn : σ ≠ 0)
    (B : ℝ × ℝ → ℝ × ℝ)
    (h : ∀ a ∈ P.U, ∀ t ∈ P.T,
      triple x y z a.1 a.2 t (-t*(B a).1) (-t*(B a).2) σ = 0) :
    x = 0 ∧ y = 0 := by
  have he (a : ℝ × ℝ) (hu : a ∈ P.U) :
      (-y)*a.1+x*a.2 = 0 := by
    refine (mul_eq_zero.mp (show σ*((-y)*a.1+x*a.2) = 0 from ?_)).resolve_left hn
    apply P.constant (B := -z*(a.1*(B a).2-a.2*(B a).1)) (C := x*(B a).2-y*(B a).1)
    intro t ht
    have ht' := h a hu t ht
    unfold triple at ht'
    linear_combination ht'
  obtain ⟨hy,hx⟩ := P.linear he
  exact ⟨hx,neg_eq_zero.mp hy⟩

end Rays

namespace Shell

lemma zero_lt (S : Shell) : S.H 0 < 1 := by
  have hh := S.homog 0 le_rfl 0
  rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  exact hh.trans_lt zero_lt_one

lemma central_image (S : Shell) {d u : E} (hd : d ≠ 0)
    (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    arc S.body 0 d u = S.curve 0 d u '' Ioo (-1 : ℝ) 1 := by
  simpa only [sub_zero,zero_smul,add_zero] using S.curve_image
    (p := 0) (q := d) (k := 0) (by simpa only [zero_smul,add_zero] using S.zero_lt)
    (by simpa only [sub_zero] using hd) hu (by simpa only [sub_zero] using ho)

def segmentMeasure (S : Shell) (d u : E) (b : ℝ) :=
  Measure.hausdorffMeasure 1 (S.curve 0 d u '' Icc (-1 : ℝ) b)

lemma full_measure (S : Shell) {d u : E} (hd : d ≠ 0)
    (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    lengthAt S.body (0,d) u = S.segmentMeasure d u 1 := by
  change Measure.hausdorffMeasure 1 (arc S.body 0 d u) = _
  unfold segmentMeasure
  rw [S.central_image hd hu ho,measure_open_image]

lemma short_measure_lt (S : Shell) {d u : E} (hd : d ≠ 0)
    (hu : u ≠ 0) (ho : inner ℝ u d = 0) {b : ℝ} (hb : -1 ≤ b) (hb' : b < 1)
    (hf : ∀ x, S.H x = 1 → ContDiffAt ℝ 1 S.H x) :
    S.segmentMeasure d u b < S.segmentMeasure d u 1 := by
  let g := S.curve 0 d u
  have hg : ContDiff ℝ 1 g := S.curve_smooth S.zero_lt hd hu ho one_ne_zero hf
  have hi : InjOn g (Icc (-1) 1) := S.curve_inj S.zero_lt hd hu ho
  have hn : g b ≠ g 1 := by
    intro he
    exact hb'.ne (hi (show b ∈ Icc (-1) 1 from ⟨hb,hb'.le⟩)
      (show (1 : ℝ) ∈ Icc (-1) 1 by simp) he)
  obtain ⟨_,hl⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) b) isCompact_Icc
  unfold segmentMeasure
  rw [length_add hb hb'.le hg.continuous.continuousOn hi]
  exact ENNReal.lt_add_right (length_ne_top hl)
    ((ENNReal.ofReal_pos.mpr (dist_pos.mpr hn)).trans_le
      (length_lower hb'.le hg.continuous.continuousOn)).ne'

lemma central_neg (S : Shell) (hs : ∀ x, S.H (-x) = S.H x)
    {d u : E} (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    S.segmentMeasure d u 1 = S.segmentMeasure (-d) (-u) 1 := by
  let R := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
  have he (t : ℝ) : S.curve 0 (-d) (-u) t = R (S.curve 0 d u t) := by
    have hv : ray (-d) (-u) t = -ray d u t := by
      rw [ray,ray,smul_neg,smul_neg,neg_add]
    have hm := S.radius_spec S.zero_lt (ray_ne hd hu ho t)
    have hn := S.radius_spec S.zero_lt (neg_ne_zero.mpr (ray_ne hd hu ho t))
    have hh : S.radius 0 (-ray d u t) = S.radius 0 (ray d u t) := by
      refine S.level_unique S.zero_lt hn.1 hm.1 hn.2 ?_
      rw [zero_add,smul_neg,hs]
      simpa only [zero_add] using hm.2
    change S.curve 0 (-d) (-u) t = -S.curve 0 d u t
    simp only [curve,hv,hh,zero_add,smul_neg]
  have hfun : S.curve 0 (-d) (-u) = R ∘ S.curve 0 d u := funext he
  unfold segmentMeasure
  rw [hfun,image_comp,R.isometry.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ))]

/-- At the right end of the parameter interval the transverse height is
    uniformly small, just from the outer radius and the orthonormal frame. -/
lemma low_tail (S : Shell) {d u : E} (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (ho : inner ℝ u d = 0) {b t : ℝ} (hb : 1/2 ≤ b) (ht : b ≤ t) (ht' : t ≤ 1) :
    inner ℝ u (S.curve 0 d u t) ≤ 4 * (1-b^2) := by
  have hd' : d ≠ 0 := norm_pos_iff.mp (by rw [hd]; norm_num)
  have hu' : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hr := S.radius_spec S.zero_lt (ray_ne hd' hu' ho t)
  have hn : inner ℝ d (S.curve 0 d u t) ≤ 2 := (real_inner_le_norm d (S.curve 0 d u t)).trans
    (by rw [hd,one_mul]; exact S.outer _ hr.2.le)
  let r := S.radius 0 (ray d u t)
  have h₁ : r * t ≤ 2 := by
    simpa only [r,curve,zero_add,real_inner_smul_right,ray,inner_add_right,
      real_inner_comm u d,ho,real_inner_self_eq_norm_sq,hd,one_pow,mul_one,mul_zero,add_zero]
      using hn
  have h₂ : r ≤ 4 := by nlinarith [mul_nonneg hr.1.le (show 0 ≤ t-1/2 by linarith)]
  have h₃ : inner ℝ u (S.curve 0 d u t) = r * (1-t^2) := by
    simp only [r,curve,zero_add,real_inner_smul_right,ray,inner_add_right,ho,
      real_inner_self_eq_norm_sq,hu,one_pow,mul_one,mul_zero]
  rw [h₃]
  exact (mul_le_mul_of_nonneg_right h₂ (by nlinarith : 0 ≤ 1-t^2)).trans
    (by nlinarith)

lemma shift_plane {p q d u : E} {α β L : ℝ}
    (hL : L ≠ 0) (hd : q-p = L • d) (hp : p = α • d + β • u) :
    plane p q u = plane 0 d u := by
  ext x
  constructor
  · rintro ⟨r,s,rfl⟩
    refine ⟨α+r*L,β+s,?_⟩
    rw [hd,hp]
    module
  · rintro ⟨r,s,rfl⟩
    refine ⟨(r-α)/L,s-β,?_⟩
    rw [hd,hp,smul_smul,div_mul_cancel₀ _ hL]
    module

lemma offset_bound (S : Shell) {p q d u : E} {α β L b : ℝ}
    (h : IsSpecialChord S.body p q) (hL : L ≠ 0) (hd : q-p = L • d)
    (hp : p = α • d + β • u) (hd₁ : ‖d‖ = 1) (hu₁ : ‖u‖ = 1) (ho : inner ℝ u d = 0)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hgap : S.segmentMeasure d u b < S.segmentMeasure (-d) (-u) 1) :
    β ≤ 4 * (1-b^2) := by
  by_contra! hβ
  have hpos : 0 < β := by nlinarith
  have hn : d ≠ 0 := norm_pos_iff.mp (by rw [hd₁]; norm_num)
  have hu : u ≠ 0 := norm_pos_iff.mp (by rw [hu₁]; norm_num)
  have hq : inner ℝ u (q-p) = 0 := by rw [hd,real_inner_smul_right,ho,mul_zero]
  have h₀ : inner ℝ u (d-0) = 0 := by rw [sub_zero,ho]
  have h₁ : inner ℝ u p = β := by
    rw [hp,inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,
      real_inner_self_eq_norm_sq,hu₁,one_pow,mul_one,mul_zero,zero_add]
  have he := shift_plane hL hd hp
  have he' : plane 0 d u = plane 0 (-d) (-u) := by
    ext x
    constructor
    · rintro ⟨r,s,rfl⟩
      exact ⟨-r,-s,by module⟩
    · rintro ⟨r,s,rfl⟩
      exact ⟨-r,-s,by module⟩
  have hs : sectionBoundary S.body p q u = sectionBoundary S.body 0 d u := by
    unfold sectionBoundary
    rw [he]
  have hs' : sectionBoundary S.body p q (-u) = sectionBoundary S.body 0 (-d) (-u) := by
    rw [section_neg,hs]
    unfold sectionBoundary
    rw [he']
  have hplus : arc S.body p q u ⊆ S.curve 0 d u '' Icc (-1 : ℝ) b := by
    rintro x ⟨hx,hx'⟩
    rw [hs] at hx
    have hh := ((half_iff hu hq).mp hx').2
    rw [inner_sub_right,h₁] at hh
    have hm : x ∈ arc S.body 0 d u :=
      ⟨hx,(half_iff hu h₀).mpr ⟨hx.1.2,by rw [sub_zero]; linarith⟩⟩
    rw [S.central_image hn hu ho] at hm
    obtain ⟨t,ht,rfl⟩ := hm
    exact ⟨t,⟨ht.1.le,le_of_not_gt (fun ht' => by
      linarith [S.low_tail hd₁ hu₁ ho hb ht'.le ht.2.le])⟩,rfl⟩
  have hminus : arc S.body 0 (-d) (-u) ⊆ arc S.body p q (-u) := by
    rintro x ⟨hx,hx'⟩
    have ht : x ∈ sectionBoundary S.body p q (-u) := by rw [hs']; exact hx
    refine ⟨ht,(half_iff (neg_ne_zero.mpr hu) (by rw [inner_neg_left,hq,neg_zero])).mpr
      ⟨ht.1.2,?_⟩⟩
    have hh := ((half_iff (p := 0) (q := -d) (neg_ne_zero.mpr hu) (by
      rw [sub_zero,inner_neg_left,inner_neg_right,ho,neg_zero,neg_zero])).mp hx').2
    rw [sub_zero,inner_neg_left] at hh
    rw [inner_neg_left,inner_sub_right,h₁]
    linarith
  apply hgap.not_ge
  rw [← S.full_measure (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hu)
    (by rw [inner_neg_left,inner_neg_right,ho,neg_zero,neg_zero])]
  have heq := ((special_iff _ _ _).mp h).2.2.2 u hu hq
  exact (measure_mono hminus).trans (heq.ge.trans (measure_mono hplus))

section Uniform

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : X → Shell}

lemma Smooth.segment {Y : Type} [TopologicalSpace Y] (h : Smooth S)
    {a : Y → X} {d u : Y → E} (ha : Continuous a) (hd : Continuous d) (hu : Continuous u)
    (hn : ∀ w, d w ≠ 0) (hm : ∀ w, u w ≠ 0) (ho : ∀ w, inner ℝ (u w) (d w) = 0)
    {b : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1) :
    Continuous (fun w => (S (a w)).segmentMeasure (d w) (u w) b) := by
  let F : Y × ℝ → Frame X × ℝ := fun w => ((a w.1,0,d w.1,u w.1),w.2)
  have hF : Continuous F := by unfold F; fun_prop
  let speed := fun w : Y => fun t : ℝ => ‖fderiv ℝ (Shell.sweep S) (F (w,t)) (0,1)‖
  have hs : Continuous (Function.uncurry speed) := by
    have hc : Continuous (fun w => fderiv ℝ (Shell.sweep S) (F w)) := by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨w,t⟩
      have ht : ContDiffAt ℝ 1 (Shell.sweep S) (F (w,t)) :=
        h.sweep _ _ _ _ _ (S (a w)).zero_lt (hn w) (hm w) (ho w)
      exact (ht.continuousAt_fderiv one_ne_zero).comp hF.continuousAt
    exact (hc.clm_apply (continuous_const (y := ((0,1) : Frame X × ℝ)))).norm
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := speed) hs (-1) b
  refine (ENNReal.continuous_ofReal.comp hc).congr ?_
  intro w
  let g := (S (a w)).curve 0 (d w) (u w)
  have hj : ∀ e, (S (a w)).H e = 1 → ContDiffAt ℝ 1 (S (a w)).H e := by
    intro e he
    exact (h.edge (a w,e) he).comp (f := fun p => (a w,p)) e
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg : ContDiff ℝ 1 g :=
    (S (a w)).curve_smooth (S (a w)).zero_lt (hn w) (hm w) (ho w) one_ne_zero hj
  have hi := (S (a w)).curve_inj (S (a w)).zero_lt (hn w) (hm w) (ho w)
  obtain ⟨_,hl⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) b) isCompact_Icc
  obtain ⟨hf,hg'⟩ := contDiff_one_iff_deriv.mp hg
  have he : speed w = fun t => ‖deriv g t‖ := by
    funext t
    unfold g
    rw [h.speed _ _ _ _ _ (S (a w)).zero_lt (hn w) (hm w) (ho w)]
  change ENNReal.ofReal (∫ t in (-1 : ℝ)..b, speed w t) = _
  rw [he,← pathLen_integral hb hl (hi.mono (Icc_subset_Icc le_rfl hb')) hf hg',
    pathLen,ENNReal.ofReal_toReal (length_ne_top hl)]
  rfl

def orthFrames := {p : E × E | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.2 p.1 = 0}

lemma orthFrames_compact : IsCompact orthFrames := by
  have hc : IsClosed orthFrames :=
    (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_snd.inner continuous_fst) continuous_const))
  apply ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset hc
  intro p hp
  exact ⟨by simpa only [Metric.mem_sphere,dist_zero_right] using hp.1,
    by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2.1⟩

/-- Near a symmetric reference body, the loss of a fixed terminal
    interval beats any imbalance between opposite central halves,
    uniformly over all oriented orthonormal frames. -/
lemma Smooth.uniform_gap (h : Smooth S) (x : X) (hs : ∀ y, (S x).H (-y) = (S x).H y)
    {b : ℝ} (hb : -1 ≤ b) (hb' : b < 1) :
    ∀ᶠ y in 𝓝 x, ∀ d u : E, ‖d‖ = 1 → ‖u‖ = 1 → inner ℝ u d = 0 →
      (S y).segmentMeasure d u b < (S y).segmentMeasure (-d) (-u) 1 := by
  let : CompactSpace orthFrames := isCompact_iff_compactSpace.mp orthFrames_compact
  let d := fun w : X × orthFrames => w.2.val.1
  let u := fun w : X × orthFrames => w.2.val.2
  have hd : Continuous d := by unfold d; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hn (w) : d w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq w.2.property.1.symm)
  have hm (w) : u w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq w.2.property.2.1.symm)
  have ho (w) : inner ℝ (u w) (d w) = 0 := w.2.property.2.2
  have h₁ := h.segment continuous_fst hd hu hn hm ho hb hb'.le
  have h₂ := h.segment continuous_fst hd.neg hu.neg
    (fun w => neg_ne_zero.mpr (hn w)) (fun w => neg_ne_zero.mpr (hm w))
    (fun w => by rw [Pi.neg_apply,Pi.neg_apply,inner_neg_left,inner_neg_right,ho,neg_zero,neg_zero])
    (by norm_num : (-1 : ℝ) ≤ 1) le_rfl
  let P (y : X) (p : orthFrames) :=
    (S y).segmentMeasure p.val.1 p.val.2 b < (S y).segmentMeasure (-p.val.1) (-p.val.2) 1
  have he : ∀ᶠ y in 𝓝 x, ∀ p ∈ (univ : Set orthFrames), P y p := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    apply (h₁.continuousAt (x := (x,p))).eventually_lt h₂.continuousAt
    change (S x).segmentMeasure (d (x,p)) (u (x,p)) b <
      (S x).segmentMeasure (-d (x,p)) (-u (x,p)) 1
    rw [← (S x).central_neg hs (hn (x,p)) (hm (x,p)) (ho (x,p))]
    apply (S x).short_measure_lt (hn (x,p)) (hm (x,p)) (ho (x,p)) hb hb'
    intro e h'
    exact (h.edge (x,e) h').comp (f := fun p => (x,p)) e
      (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [he] with y hy
  intro t v ht hv htv
  exact hy ⟨(t,v),ht,hv,htv⟩ (mem_univ _)

lemma Smooth.uniform_offset (h : Smooth S) (x : X) (hs : ∀ y, (S x).H (-y) = (S x).H y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ p q, IsSpecialChord (S y).body p q → ‖proj (p,q) p‖ < δ := by
  let b := 1 - min (δ/16) (1/4)
  have hb : 1/2 ≤ b := by
    unfold b
    linarith [min_le_right (δ/16) (1/4)]
  have hb' : b < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have hsmall : 4 * (1-b^2) < δ := by
    have h₁ : 1-b ≤ δ/16 := by
      unfold b
      linarith [min_le_left (δ/16) (1/4)]
    nlinarith [sq_nonneg (1-b)]
  filter_upwards [h.uniform_gap x hs (by linarith : -1 ≤ b) hb'] with y hy
  intro p q hp
  let l := proj (p,q) p
  by_cases hl : l = 0
  · change ‖l‖ < δ
    rwa [hl,norm_zero]
  have hd := sub_ne_zero.mpr hp.2.2.1.symm
  let d := ‖q-p‖⁻¹ • (q-p)
  let u := ‖l‖⁻¹ • l
  have hd' : 0 < ‖q-p‖ := norm_pos_iff.mpr hd
  have hu' : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hd₁ : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd'.le),
      inv_mul_cancel₀ hd'.ne']
  have hu₁ : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu'.le),inv_mul_cancel₀ hu'.ne']
  have ho : inner ℝ u d = 0 := by
    unfold u d
    rw [real_inner_smul_left,real_inner_smul_right,
      show inner ℝ l (q-p) = 0 from proj_perp _ _,mul_zero,mul_zero]
  have he : q-p = ‖q-p‖ • d := (smul_inv_smul₀ hd'.ne' _).symm
  let r := inner ℝ p (q-p) / inner ℝ (q-p) (q-p)
  have he' : p = (r * ‖q-p‖) • d + ‖l‖ • u := by
    rw [mul_smul,← he,show ‖l‖ • u = l from smul_inv_smul₀ hu'.ne' _]
    change p = r • (q-p) + (p - r • (q-p))
    module
  exact ((S y).offset_bound hp hd'.ne' he he' hd₁ hu₁ ho hb hb'.le
    (hy d u hd₁ hu₁ ho)).trans_lt hsmall

end Uniform

end Shell

namespace Rays

abbrev Coord := ℝ × ℝ × ℝ
abbrev Angles := ℝ × ℝ

def base (w : Angles) : Coord := (Real.cos w.1, Real.sin w.1, w.2)

def det (d a b : Coord) :=
  triple d.1 d.2.1 d.2.2 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2

def spans (f : Angles → Coord) : Prop :=
  ∀ x y z : ℝ, (∀ w, x * (f w).1 + y * (f w).2.1 + z * (f w).2.2 = 0) →
    x = 0 ∧ y = 0 ∧ z = 0

lemma base_spans : spans base := by
  intro x y z h
  have hx : x = 0 := by simpa [base] using h (0,0)
  have hy : y = 0 := by simpa [base] using h (Real.pi/2,0)
  exact ⟨hx,hy,by simpa [base,hx] using h (0,1)⟩

lemma cross_exists {d : Coord} (hd : d ≠ 0) {f : Angles → Coord} (hf : spans f) :
    ∃ v w : Angles, det d (base v) (f w) ≠ 0 := by
  by_contra! h
  have he (v : Angles) :
      -d.2.2 * (base v).2.1 + d.2.1 * (base v).2.2 = 0 ∧
      d.2.2 * (base v).1 - d.1 * (base v).2.2 = 0 ∧
      d.1 * (base v).2.1 - d.2.1 * (base v).1 = 0 := by
    apply hf
    intro w
    have hh := h v w
    unfold det triple at hh
    linear_combination hh
  have h₁ := (he (0,0)).2
  have h₂ := (he (Real.pi/2,0)).2.2
  simp [base] at h₁ h₂
  exact hd (Prod.ext h₂ (Prod.ext h₁.2 h₁.1))

lemma nonzero_dense {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hn : ∃ x, f x ≠ 0) :
    Dense {x | f x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb⟩ := hn
  by_contra h
  have he : f =ᶠ[𝓝 a] 0 := by
    filter_upwards [hU.mem_nhds ha] with t ht
    exact Classical.byContradiction fun h' => h ⟨t,ht,h'⟩
  exact hb (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ a) he (mem_univ b))

/-- The avoidance conditions on different patches are analytic as a
    function of all seven centers. A single dense intersection suffices. -/
lemma seven {I : Type} [Finite I] (e : I) (f : I → Angles → Coord)
    (hs : ∀ i, spans (f i)) (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    (d : Coord) (hd : d ≠ 0)
    (hself : ∀ i, i ≠ e → ∃ w, det d (base w) (f i w) ≠ 0)
    (U : Set Angles) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ w : Fin 7 → Angles, (∀ j, w j ∈ U) ∧
      ∀ j k i, j ≠ k ∨ i ≠ e → det d (base (w j)) (f i (w k)) ≠ 0 := by
  classical
  let J := {p : Fin 7 × Fin 7 × I // p.1 ≠ p.2.1 ∨ p.2.2 ≠ e}
  let F (p : J) (w : Fin 7 → Angles) :=
    det d (base (w p.val.1)) (f p.val.2.2 (w p.val.2.1))
  have han (p : J) : AnalyticOnNhd ℝ (F p) univ := by
    intro w _
    have hh (j : Fin 7) : AnalyticAt ℝ (fun v : Fin 7 → Angles => v j) w :=
      (ContinuousLinearMap.proj j : (Fin 7 → Angles) →L[ℝ] Angles).analyticAt w
    have ht : AnalyticAt ℝ (fun v : Fin 7 → Angles => f p.val.2.2 (v p.val.2.1)) w :=
      (ha p.val.2.2 _ (mem_univ _)).comp (hh p.val.2.1)
    have hb : AnalyticAt ℝ (fun v : Fin 7 → Angles => base (v p.val.1)) w := by
      have hc : AnalyticAt ℝ base (w p.val.1) :=
        (Real.analyticAt_cos.comp analyticAt_fst).prod
          ((Real.analyticAt_sin.comp analyticAt_fst).prod analyticAt_snd)
      exact hc.comp (f := fun v : Fin 7 → Angles => v p.val.1) (hh p.val.1)
    have ax := analyticAt_fst.comp hb
    have ay := analyticAt_fst.comp (analyticAt_snd.comp hb)
    have az := analyticAt_snd.comp (analyticAt_snd.comp hb)
    have bx := analyticAt_fst.comp ht
    have by' := analyticAt_fst.comp (analyticAt_snd.comp ht)
    have bz := analyticAt_snd.comp (analyticAt_snd.comp ht)
    have dx : AnalyticAt ℝ (fun _ => d.1) w := analyticAt_const
    have dy : AnalyticAt ℝ (fun _ => d.2.1) w := analyticAt_const
    have dz : AnalyticAt ℝ (fun _ => d.2.2) w := analyticAt_const
    exact ((dz.mul ((ax.mul by').sub (ay.mul bx))).sub
      (az.mul ((dx.mul by').sub (dy.mul bx)))).add (bz.mul ((dx.mul ay).sub (dy.mul ax)))
  have he (p : J) : ∃ w, F p w ≠ 0 := by
    obtain ⟨⟨j,k,i⟩,h⟩ := p
    rcases h with hjk|hi
    · obtain ⟨v,w,hw⟩ := cross_exists hd (hs i)
      refine ⟨Function.update (fun _ => w) j v,?_⟩
      simpa only [F,Function.update_self,Function.update_of_ne (Ne.symm hjk)] using hw
    · obtain ⟨w,hw⟩ := hself i hi
      exact ⟨fun _ => w,hw⟩
  have hdense : Dense (⋂ p : J, {w | F p w ≠ 0}) := by
    apply dense_iInter_of_isOpen _ (fun p => nonzero_dense (han p) (he p))
    intro p
    exact (isClosed_eq (continuousOn_univ.mp (han p).continuousOn)
      continuous_const).isOpen_compl
  let W := ⋂ j : Fin 7, (fun w : Fin 7 → Angles => w j) ⁻¹' U
  have hw : IsOpen W := isOpen_iInter_of_finite fun j => hU.preimage (continuous_apply j)
  obtain ⟨v,hv⟩ := hn
  obtain ⟨w,h₁,h₂⟩ := dense_iff_inter_open.mp hdense W hw
    ⟨fun _ => v,mem_iInter.mpr fun _ => hv⟩
  exact ⟨w,fun j => mem_iInter.mp h₁ j,fun j k i h => mem_iInter.mp h₂ ⟨(j,k,i),h⟩⟩

def angles : Patch where
  U := range (fun θ : ℝ => (Real.cos θ, Real.sin θ))
  T := univ
  basis := by
    refine ⟨_,⟨0,rfl⟩,_,⟨Real.pi/2,rfl⟩,?_⟩
    simp
  levels := ⟨0,mem_univ _,1,mem_univ _,2,mem_univ _,by norm_num⟩

lemma turn_test {d : Coord} (hd : d ≠ 0) {c s : ℝ} (hs : s ≠ 0) :
    ∃ w : Angles, det d (base w)
      (c*Real.cos w.1-s*Real.sin w.1,s*Real.cos w.1+c*Real.sin w.1,w.2) ≠ 0 := by
  by_contra! h
  have he : d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 = 0 := by
    apply rotation angles (c := c) hs
    rintro _ ⟨θ,rfl⟩ t _
    exact h (θ,t)
  exact hd (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))

lemma reflection_test {d : Coord} {c s : ℝ} (hu : c^2+s^2 = 1)
    (hd : ¬ (c*d.1 + s*d.2.1 = d.1 ∧ s*d.1-c*d.2.1 = d.2.1 ∧ d.2.2 = 0)) :
    ∃ w : Angles, det d (base w)
      (c*Real.cos w.1+s*Real.sin w.1,s*Real.cos w.1-c*Real.sin w.1,-w.2) ≠ 0 := by
  by_contra! h
  apply hd
  apply halfTurn angles
  · by_cases hs : s = 0
    · refine ⟨_,⟨Real.pi/4,rfl⟩,?_⟩
      have hc : c ≠ 0 := by intro e; norm_num [e,hs] at hu
      simp only [Real.sin_pi_div_four,Real.cos_pi_div_four,hs,zero_mul,zero_sub]
      exact neg_ne_zero.mpr (by
        have hh : 0 < Real.sqrt 2 / 2 := by positivity
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hh.ne') hh.ne')
    · exact ⟨_,⟨0,rfl⟩,by simpa using hs⟩
  · rintro _ ⟨θ,rfl⟩ t _
    exact h (θ,t)

lemma meridian_test {d : Coord} {σ : ℝ} (hn : σ ≠ 0)
    (B : ℝ × ℝ → ℝ × ℝ) (hd : ¬ (d.1 = 0 ∧ d.2.1 = 0)) :
    ∃ w : Angles, det d (base w)
      (-(w.2)*(B (Real.cos w.1,Real.sin w.1)).1,
       -(w.2)*(B (Real.cos w.1,Real.sin w.1)).2,σ) ≠ 0 := by
  by_contra! h
  apply hd
  apply meridianCopy angles (z := d.2.2) hn B
  rintro _ ⟨θ,rfl⟩ t _
  exact h (θ,t)

end Rays

/-- A closed ambient constraint may encode centered lines. The set of
    lines still to be excluded need not itself be closed. -/
lemma countable_patches {D F : Set Endpoints} (hD : D.Nonempty) (hF : IsClosed F)
    (P : Set Endpoints → Prop)
    (h : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∀ K : Set Endpoints, IsCompact K → K ⊆ U ∩ F → P K)
    (hd : D ⊆ F) :
    ∃ K : ℕ → Set Endpoints, (∀ i, IsCompact (K i) ∧ K i ⊆ F ∧ P (K i)) ∧
      ∀ z ∈ D, ∃ i, z ∈ K i := by
  have hlocal (x) (hx : x ∈ D) :
      ∃ K ∈ 𝓝[D] x, IsCompact K ∧ K ⊆ F ∧ P K := by
    obtain ⟨U,hU,hp⟩ := h x hx
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    have hk := (isCompact_closedBall x r).inter_right hF
    exact ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr))
      (mem_of_superset self_mem_nhdsWithin hd),hk,inter_subset_right,
      hp _ hk (inter_subset_inter hs (Subset.refl _))⟩
  choose! K hK hc hs hp using hlocal
  obtain ⟨t,ht,htc,htD⟩ := TopologicalSpace.countable_cover_nhdsWithin hK
  obtain ⟨x,hx⟩ := hD
  obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (htD hx)
  obtain ⟨f,rfl⟩ := htc.exists_eq_range ⟨y,hy⟩
  refine ⟨fun i => K (f i),fun i => ⟨hc _ (ht (mem_range_self i)),
    hs _ (ht (mem_range_self i)),hp _ (ht (mem_range_self i))⟩,?_⟩
  intro z hz
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := mem_iUnion₂.mp (htD hz)
  exact ⟨i,hi⟩

namespace Shell

def quarter (S : Shell) (a u : E) : Set E :=
  {x | S.H x = 1 ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • a + t • u}

def rim (S : Shell) (u : E) : Set E :=
  {x | S.H x = 1 ∧ ∃ t : ℝ, 0 < t ∧ x = t • u}

lemma quarter_coord (S : Shell) {a u x : E} (ha : ‖a‖ = 1)
    (hu : ‖u‖ = 1) (ho : inner ℝ u a = 0) :
    x ∈ S.quarter a u ↔ S.H x = 1 ∧ 0 < inner ℝ a x ∧ 0 < inner ℝ u x ∧
      x = inner ℝ a x • a + inner ℝ u x • u := by
  constructor
  · rintro ⟨hx,s,t,hs,ht,rfl⟩
    have h₁ : inner ℝ a (s • a + t • u) = s := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm u a,ho,
        real_inner_self_eq_norm_sq,ha,one_pow,mul_one,mul_zero,add_zero]
    have h₂ : inner ℝ u (s • a + t • u) = t := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,
        real_inner_self_eq_norm_sq,hu,one_pow,mul_one,mul_zero,zero_add]
    rw [h₁,h₂]
    exact ⟨hx,hs,ht,rfl⟩
  · rintro ⟨hx,hs,ht,he⟩
    exact ⟨hx,_,_,hs,ht,he⟩

lemma quarter_meas (S : Shell) {a u : E} (ha : ‖a‖ = 1)
    (hu : ‖u‖ = 1) (ho : inner ℝ u a = 0) : MeasurableSet (S.quarter a u) := by
  have he : S.quarter a u = {x | S.H x = 1} ∩
      ({x | 0 < inner ℝ a x} ∩ ({x | 0 < inner ℝ u x} ∩
      {x | x = inner ℝ a x • a + inner ℝ u x • u})) := by
    ext x
    exact S.quarter_coord ha hu ho
  rw [he]
  exact (isClosed_eq S.cont continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
      ((isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
        (isClosed_eq continuous_id (by fun_prop)).measurableSet))

lemma rim_eq (S : Shell) {u : E} (hu : S.H u = 1) : S.rim u = {u} := by
  ext x
  constructor
  · rintro ⟨he,t,ht,rfl⟩
    rw [S.homog _ ht.le,hu,mul_one] at he
    have hh : t = 1 := by nlinarith
    rw [hh,one_smul]
    rfl
  · intro hx
    have h : x = u := hx
    subst x
    exact ⟨hu,1,one_pos,(one_smul ℝ u).symm⟩

lemma meridian_partition (S : Shell) (a u : E) :
    arc S.body a (-a) u = S.quarter a u ∪ S.quarter (-a) u ∪ S.rim u := by
  have hz : (0 : E) ∈ plane a (-a) u := ⟨1/2,0,by module⟩
  rw [arc_eq S.solid S.zero_inside hz]
  ext x
  constructor
  · rintro ⟨hx,s,t,ht,rfl⟩
    have he := S.edge.mp hx
    rcases lt_trichotomy (2*s) 1 with h|h|h
    · exact .inl (.inl ⟨he,1-2*s,t,sub_pos.mpr h,ht,by module⟩)
    · have hs : s = 1/2 := by linarith
      subst s
      exact .inr ⟨he,t,ht,by module⟩
    · exact .inl (.inr ⟨he,2*s-1,t,sub_pos.mpr h,ht,by module⟩)
  · rintro ((⟨hx,s,t,_,ht,rfl⟩|⟨hx,s,t,_,ht,rfl⟩)|⟨hx,t,ht,rfl⟩)
    · exact ⟨S.edge.mpr hx,(1-s)/2,t,ht,by module⟩
    · exact ⟨S.edge.mpr hx,(1+s)/2,t,ht,by module⟩
    · exact ⟨S.edge.mpr hx,1/2,t,ht,by module⟩

lemma rotate_quarter (S : Shell) {a u : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (ho : inner ℝ u a = 0)
    (h : ∀ s t : ℝ, 0 < s → 0 < t →
      (S.H (s • a + t • u) = 1 ↔ S.H (t • a + s • (-u)) = 1)) :
    ∃ R : E ≃ᵢ E, R '' S.quarter a u = S.quarter a (-u) := by
  let L := (Submodule.span ℝ {a-u})ᗮ
  let K := Submodule.span ℝ ({a} : Set E)
  have h₁ : L.reflection a = u := Submodule.reflection_sub (ha.trans hu.symm)
  have h₂ : L.reflection u = a := by
    exact (congrArg L.reflection h₁.symm).trans (L.reflection_reflection a)
  have h₃ : K.reflection a = a :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)
  have h₄ : K.reflection u = -u :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho)
  let R := L.reflection.trans K.reflection
  have he (s t : ℝ) : R (s • a + t • u) = t • a + s • (-u) := by
    change K.reflection (L.reflection _) = _
    rw [map_add,map_smul,map_smul,h₁,h₂,map_add,map_smul,map_smul,h₃,h₄,add_comm]
  refine ⟨R.toIsometryEquiv,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨hx,s,t,hs,ht,rfl⟩,rfl⟩
    change R (s • a + t • u) ∈ _
    rw [he]
    exact ⟨(h s t hs ht).mp hx,t,s,ht,hs,rfl⟩
  · rintro ⟨hx,t,s,ht,hs,rfl⟩
    exact ⟨_,⟨(h s t hs ht).mpr hx,s,t,hs,ht,rfl⟩,he s t⟩

def pieces (S : Shell) (a u : E) : Fin 3 → Set E :=
  ![S.quarter a u,S.quarter (-a) u,S.rim u]

lemma pieces_spec (S : Shell) {a u : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (ho : inner ℝ u a = 0) (he : S.H u = 1) :
    arc S.body a (-a) u = ⋃ i, S.pieces a u i ∧
    (∀ i j, i ≠ j → Disjoint (S.pieces a u i) (S.pieces a u j)) ∧
    (∀ i, MeasurableSet (S.pieces a u i)) := by
  have hb : ‖-a‖ = 1 := by rw [norm_neg,ha]
  have ho' : inner ℝ u (-a) = 0 := by rw [inner_neg_right,ho,neg_zero]
  have h₁ : Disjoint (S.quarter a u) (S.quarter (-a) u) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hh := ((S.quarter_coord ha hu ho).mp hx).2.1
    have hg := ((S.quarter_coord hb hu ho').mp hy).2.1
    rw [inner_neg_left] at hg
    linarith
  have h₂ (b : E) (hn : ‖b‖ = 1) (hp : inner ℝ u b = 0) :
      Disjoint (S.quarter b u) (S.rim u) := by
    rw [S.rim_eq he,Set.disjoint_left]
    intro x hx hx'
    have he' : x = u := hx'
    subst x
    have hh := ((S.quarter_coord hn hu hp).mp hx).2.1
    rw [real_inner_comm u b,hp] at hh
    exact lt_irrefl _ hh
  refine ⟨?_,?_,?_⟩
  · rw [S.meridian_partition]
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ((hx|hx)|hx)
      · exact ⟨0,hx⟩
      · exact ⟨1,hx⟩
      · exact ⟨2,hx⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact .inl (.inl hi)
      · exact .inl (.inr hi)
      · exact .inr hi
  · intro i j hij
    have h₃ := h₂ a ha ho
    have h₄ := h₂ (-a) hb ho'
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (hij rfl)
      | exact h₁
      | exact h₁.symm
      | exact h₃
      | exact h₃.symm
      | exact h₄
      | exact h₄.symm
  · intro i
    fin_cases i
    · exact S.quarter_meas ha hu ho
    · exact S.quarter_meas hb hu ho'
    · change MeasurableSet (S.rim u)
      rw [S.rim_eq he]
      exact measurableSet_singleton _

lemma meridian_match (S : Shell) {a u : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (ho : inner ℝ u a = 0) (he : S.H u = 1) (he' : S.H (-u) = 1)
    (h : ∀ b ∈ ({a,-a} : Set E), ∀ s t : ℝ, 0 < s → 0 < t →
      (S.H (s • b + t • u) = 1 ↔ S.H (t • b + s • (-u)) = 1)) :
    Matched (arc S.body a (-a) u) (arc S.body a (-a) (-u)) := by
  obtain ⟨R,hR⟩ := S.rotate_quarter ha hu ho (h a (by simp))
  obtain ⟨T,hT⟩ := S.rotate_quarter (a := -a) (by rw [norm_neg,ha]) hu
    (by rw [inner_neg_right,ho,neg_zero]) (h (-a) (by simp))
  obtain ⟨h₁,h₂,h₃⟩ := S.pieces_spec ha hu ho he
  obtain ⟨k₁,k₂,k₃⟩ := S.pieces_spec ha (by rw [norm_neg,hu] : ‖-u‖ = 1)
    (by rw [inner_neg_left,ho,neg_zero]) he'
  let N := ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)).toIsometryEquiv
  refine ⟨3,S.pieces a u,S.pieces a (-u),![R,T,N],h₁,k₁,h₂,k₂,h₃,k₃,?_⟩
  intro i
  fin_cases i
  · exact hR
  · exact hT
  · change N '' S.rim u = S.rim (-u)
    rw [S.rim_eq he,S.rim_eq he',image_singleton]
    rfl

end Shell

namespace Shell

/-- A gradient bound controls the error on the ball of radius ‖y-x‖.
    This works even when the Hessian is undefined at the origin. -/
lemma remainder {F : E → ℝ} (hf : Differentiable ℝ F)
    (hL : ∀ x y, ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ‖y-x‖/2) (x y : E) :
    ‖F y - F x - fderiv ℝ F x (y-x)‖ ≤ ‖y-x‖^2/2 := by
  have hb (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ ‖y-x‖/2 := by
    rw [Metric.mem_closedBall,dist_eq_norm_sub] at hz
    exact (hL x z).trans (by linarith)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall x ‖y-x‖ by rw [Metric.mem_closedBall,dist_eq_norm_sub])
  exact he.trans_eq (by ring)

lemma support {F : E → ℝ} (hf : Differentiable ℝ F)
    (hL : ∀ x y, ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ‖y-x‖/2) (x y : E) :
    ‖x‖^2 + F x + 2 * inner ℝ (y-x) x + fderiv ℝ F x (y-x) + ‖y-x‖^2/2 ≤
      ‖y‖^2 + F y := by
  have he := remainder hf hL x y
  rw [Real.norm_eq_abs] at he
  rw [inner_sub_left,real_inner_self_eq_norm_sq]
  linarith [(abs_le.mp he).1,norm_sub_sq_real y x]

lemma strong_combo {F : E → ℝ} (hf : Differentiable ℝ F)
    (hL : ∀ x y, ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ‖y-x‖/2)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    let z := a • x + b • y
    ‖z‖^2 + F z + a*(‖x-z‖^2/2) + b*(‖y-z‖^2/2) ≤
      a*(‖x‖^2 + F x) + b*(‖y‖^2 + F y) := by
  intro z
  have hz : a • (x-z) + b • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    exact sub_self _
  have h₁ : a * inner ℝ (x-z) z + b * inner ℝ (y-z) z = 0 := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← inner_add_left,hz,inner_zero_left]
  have h₂ : a * fderiv ℝ F z (x-z) + b * fderiv ℝ F z (y-z) = 0 := by
    have he := congrArg (fderiv ℝ F z) hz
    simpa only [map_add,map_smul,smul_eq_mul,map_zero] using he
  have h₃ := mul_le_mul_of_nonneg_left (support hf hL z x) ha
  have h₄ := mul_le_mul_of_nonneg_left (support hf hL z y) hb
  linarith [congrArg (fun r => r * (‖z‖^2 + F z)) hab]

def perturb (F : E → ℝ) (hf : Differentiable ℝ F)
    (hL : ∀ x y, ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ‖y-x‖/2)
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    (h₀ : fderiv ℝ F 0 = 0) : Shell where
  H x := ‖x‖^2 + F x
  cont := (continuous_norm.pow 2).add hf.continuous
  cv := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have he := strong_combo hf hL x y ha hb hab
    change ‖z‖^2 + F z ≤ a*(‖x‖^2 + F x) + b*(‖y‖^2 + F y)
    have h₁ : 0 ≤ a*(‖x-z‖^2/2) := by positivity
    have h₂ : 0 ≤ b*(‖y-z‖^2/2) := by positivity
    exact (le_add_of_nonneg_right h₁).trans ((le_add_of_nonneg_right h₂).trans he)
  homog := by
    intro t ht x
    rw [norm_smul,Real.norm_of_nonneg ht,hF _ ht,mul_pow,mul_add]
  outer := by
    intro x hx
    have hz := hF 0 le_rfl 0
    norm_num at hz
    have he := support hf hL 0 x
    rw [norm_zero,hz,inner_zero_right,h₀,zero_apply,sub_zero] at he
    nlinarith

end Shell

namespace Shell

lemma arc_scale (S : Shell) (a u : E) {c : ℝ} (hc : 0 < c) :
    arc S.body a (-a) (c • u) = arc S.body a (-a) u := by
  have hz (v : E) : (0 : E) ∈ plane a (-a) v := ⟨1/2,0,by module⟩
  rw [arc_eq S.solid S.zero_inside (hz _),arc_eq S.solid S.zero_inside (hz _)]
  congr 1
  ext x
  constructor
  · rintro ⟨s,t,ht,rfl⟩
    exact ⟨s,t*c,mul_pos ht hc,by rw [smul_smul]⟩
  · rintro ⟨s,t,ht,rfl⟩
    exact ⟨s,t/c,div_pos ht hc,by rw [smul_smul,div_mul_cancel₀ _ hc.ne']⟩

lemma meridian_keep (S : Shell) {a : E} (ha : ‖a‖ = 1)
    (he : ∀ v : E, ‖v‖ = 1 → inner ℝ v a = 0 → S.H v = 1)
    (h : ∀ v : E, ‖v‖ = 1 → inner ℝ v a = 0 →
      ∀ b ∈ ({a,-a} : Set E), ∀ s t : ℝ, 0 < s → 0 < t →
        (S.H (s • b + t • v) = 1 ↔ S.H (t • b + s • (-v)) = 1))
    (u : E) (hu : u ≠ 0) (ho : inner ℝ u (-a-a) = 0) :
    Matched (arc S.body a (-a) u) (arc S.body a (-a) (-u)) := by
  have hp := norm_pos_iff.mpr hu
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  have hv' : inner ℝ v a = 0 := by
    rw [inner_sub_right,inner_neg_right] at ho
    unfold v
    rw [real_inner_smul_left,show inner ℝ u a = 0 by linarith,mul_zero]
  have hm := S.meridian_match ha hv hv' (he v hv hv')
    (he (-v) (by rw [norm_neg,hv]) (by rw [inner_neg_left,hv',neg_zero])) (h v hv hv')
  unfold v at hm
  rw [← smul_neg,S.arc_scale _ _ (inv_pos.mpr hp),S.arc_scale _ _ (inv_pos.mpr hp)] at hm
  exact hm

end Shell

namespace Axes

def horizontal (θ : ℝ) : E := !₂[Real.cos θ, Real.sin θ, 0]
def vertical : E := !₂[0,0,1]

lemma norm_horizontal (θ : ℝ) : ‖horizontal θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]
  have h : inner ℝ (horizontal θ) (horizontal θ) = 1 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_succ,horizontal]
  rw [h,Real.sqrt_one]

lemma norm_vertical : ‖vertical‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]
  rw [PiLp.inner_apply]
  simp [vertical,Fin.sum_univ_succ]

lemma horizontal_ne {θ φ : ℝ} (h : θ < φ) (h' : φ - θ < Real.pi) :
    ¬ (horizontal θ = horizontal φ ∨ horizontal θ = -horizontal φ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) h'
  rw [Real.sin_sub] at hs
  rintro (e|e)
  · have h₀ : Real.cos θ = Real.cos φ := congrArg (fun v : E => v 0) e
    have h₁ : Real.sin θ = Real.sin φ := congrArg (fun v : E => v 1) e
    rw [h₀,h₁] at hs
    nlinarith
  · have h₀ : Real.cos θ = -Real.cos φ := congrArg (fun v : E => v 0) e
    have h₁ : Real.sin θ = -Real.sin φ := congrArg (fun v : E => v 1) e
    rw [h₀,h₁] at hs
    nlinarith

def angle (m i : ℕ) : ℝ := i * (Real.pi / m)

def axis {n : ℕ} (m : ℕ) (i : Fin n) : E :=
  if i.val < m then horizontal (angle m i) else vertical

lemma norm_axis {n : ℕ} (m : ℕ) (i : Fin n) : ‖axis m i‖ = 1 := by
  unfold axis
  split
  · exact norm_horizontal _
  · exact norm_vertical

lemma separated {n m : ℕ} (hm : n ≤ m+1) (i j : Fin n)
    (he : axis m i = axis m j ∨ axis m i = -axis m j) : i = j := by
  have aux (a b : Fin n) (hab : a.val < b.val) :
      ¬ (axis m a = axis m b ∨ axis m a = -axis m b) := by
    have ha : a.val < m := by omega
    unfold axis
    rw [if_pos ha]
    by_cases hb : b.val < m
    · rw [if_pos hb]
      have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hr := div_pos Real.pi_pos hp
      apply horizontal_ne
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hr
      · have h₁ : angle m b < Real.pi := by
          calc
            angle m b < (m : ℝ) * (Real.pi / m) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hb) hr
            _ = Real.pi := mul_div_cancel₀ _ hp.ne'
        exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hr.le)).trans_lt h₁
    · rw [if_neg hb]
      rintro (e|e)
      · have : (0 : ℝ) = 1 := congrArg (fun v : E => v 2) e
        exact zero_ne_one this
      · have : (0 : ℝ) = -1 := congrArg (fun v : E => v 2) e
        norm_num at this
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (aux i j h he)
  · exact Fin.ext h
  · exact False.elim (aux j i h (he.imp Eq.symm (fun e => by rw [e,neg_neg])))

end Axes

namespace Shell

lemma gradient_homogeneous {F : E → ℝ}
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    {c : ℝ} (hc : 0 < c) (x : E) :
    fderiv ℝ F (c • x) = c • fderiv ℝ F x := by
  have h : (fun x => F (c • x)) = (c^2) • F := funext (hF c hc.le)
  apply smul_right_injective _ hc.ne'
  dsimp only
  rw [← fderiv_comp_smul,h,fderiv_const_smul_field,Pi.smul_apply,smul_smul,sq]

lemma hessian_homogeneous {F : E → ℝ}
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    {c : ℝ} (hc : 0 < c) (x : E) :
    fderiv ℝ (fderiv ℝ F) (c • x) = fderiv ℝ (fderiv ℝ F) x := by
  have h : (fun x => fderiv ℝ F (c • x)) = c • fderiv ℝ F :=
    funext (gradient_homogeneous hF hc)
  apply smul_right_injective _ hc.ne'
  dsimp only
  rw [← fderiv_comp_smul,h]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c) x

lemma norm_direction {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma origin_gradient {F : E → ℝ}
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    (h : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ 1) :
    HasFDerivAt F (0 : E →L[ℝ] ℝ) 0 := by
  have hz := hF 0 le_rfl 0
  norm_num at hz
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero,hz,zero_apply]
  have hn : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  refine squeeze_zero (fun x => by positivity) (fun x => ?_) hn
  by_cases hx : x = 0
  · simp [hx]
  have hh := h (‖x‖⁻¹ • x) (norm_direction hx)
  have hp := norm_pos_iff.mpr hx
  rw [hF _ (by positivity),norm_mul,Real.norm_of_nonneg (sq_nonneg _),inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_pos hp),mul_one] at hh
  rwa [inv_mul_le_iff₀ hp,← sq]

/-- The unit sphere controls the gradient even on segments through the origin. -/
lemma gradient_lip {F : E → ℝ}
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    (h₀ : fderiv ℝ F 0 = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ (fderiv ℝ F) x)
    (hg : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ F x‖ ≤ 1/8)
    (hh : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 1/2)
    (x y : E) : ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ‖y-x‖/2 := by
  have g (z : E) : ‖fderiv ℝ F z‖ ≤ ‖z‖ * (1/8) := by
    by_cases hz : z = 0
    · simp [hz,h₀]
    have h := hg _ (norm_direction hz)
    have hp := norm_pos_iff.mpr hz
    rwa [gradient_homogeneous hF (inv_pos.mpr hp),norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp] at h
  by_cases hr : ‖x‖ ≤ ‖y-x‖
  · have hy : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-x) x
    exact (norm_sub_le _ _).trans (by linarith [g x,g y,norm_nonneg (y-x)])
  have nz (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) : z ≠ 0 := by
    rintro rfl
    exact hr (by simpa only [Metric.mem_closedBall,dist_zero_left] using hz)
  have bound (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ 1/2 := by
    have h := hh _ (norm_direction (nz z hz))
    rwa [hessian_homogeneous hF (inv_pos.mpr (norm_pos_iff.mpr (nz z hz)))] at h
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd z (nz z hz)) bound (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall x ‖y-x‖ by rw [Metric.mem_closedBall,dist_eq_norm_sub])
  exact h.trans_eq (by ring)

/-- Only data on the compact sphere have to be estimated. -/
def ofSphere (F : E → ℝ)
    (hF : ∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t^2 * F x)
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 F x)
    (h : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ 1)
    (hg : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ F x‖ ≤ 1/8)
    (hh : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 1/2) : Shell :=
  perturb F (by
    intro x
    rcases eq_or_ne x 0 with rfl|hx
    · exact (origin_gradient hF h).differentiableAt
    · exact (hd x hx).differentiableAt (by norm_num))
    (gradient_lip hF (origin_gradient hF h).fderiv
      (fun x hx => ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero) hg hh) hF (origin_gradient hF h).fderiv

end Shell

namespace Series

abbrev Index := ℕ × Fin 7
abbrev Space := lp (fun _ : Index => ℝ) 2

def coord (i : Index) : Space →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Index => ℝ) 2 i
def inject (i : Index) : ℝ →L[ℝ] Space :=
  lp.singleContinuousLinearMap ℝ (fun _ : Index => ℝ) 2 i

def clip (t : ℝ) : ℝ := Real.arctan t / Real.pi

lemma clip_norm (t : ℝ) : ‖clip t‖ ≤ 1 := by
  rw [clip,Real.norm_eq_abs,abs_le]
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan t,Real.pi_pos]
  · rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two t,Real.pi_pos]

lemma clip_deriv (t : ℝ) : 0 < deriv clip t := by
  rw [show deriv clip t = _ from ((Real.hasDerivAt_arctan t).div_const Real.pi).deriv]
  positivity

def term (r : Index → ℝ≥0) (v : Controls) (i : Index) : Space :=
  (r i : ℝ) • inject i (clip (v i.1 i.2))

lemma term_norm (r : Index → ℝ≥0) (v : Controls) (i : Index) :
    ‖term r v i‖ ≤ r i := by
  unfold term inject
  rw [norm_smul,Real.norm_of_nonneg (by positivity),lp.singleContinuousLinearMap_apply,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact mul_le_of_le_one_right (by positivity) (clip_norm _)

def embed (r : Index → ℝ≥0) (v : Controls) : Space := ∑' i, term r v i

lemma embed_cont {r : Index → ℝ≥0} (hr : Summable (fun i => (r i : ℝ))) :
    Continuous (embed r) := by
  apply continuous_tsum (fun i => ?_) hr (fun i v => term_norm r v i)
  unfold term clip
  fun_prop

lemma embed_small {r : Index → ℝ≥0} (hr : Summable (fun i => (r i : ℝ))) (v : Controls) :
    ‖embed r v‖ ≤ ∑' i, (r i : ℝ) := by
  have hs : Summable (fun i => ‖term r v i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_norm r v) hr
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (term_norm r v) hr)

lemma embed_coord {r : Index → ℝ≥0} (hr : Summable (fun i => (r i : ℝ))) (v : Controls)
    (i : Index) : coord i (embed r v) = (r i : ℝ) * clip (v i.1 i.2) := by
  have hs : Summable (term r v) := Summable.of_norm_bounded hr (term_norm r v)
  rw [embed,(coord i).map_tsum hs,tsum_eq_single i]
  · rw [term,map_smul,smul_eq_mul]
    exact congrArg ((r i : ℝ) * ·) (lp.single_apply_self 2 i _)
  · intro j hji
    rw [term,map_smul]
    have h : coord i (inject j (clip (v j.1 j.2))) = 0 := lp.single_apply_ne 2 j _ hji.symm
    rw [h,smul_zero]

end Series

namespace Shell

open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma partial_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m n : ℕ∞ω} {F : X → E → Y} {p : X × E}
    (h : ContDiffAt ℝ n (Function.uncurry F) p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun a => fderiv ℝ (F a)) p := by
  let G : (X × E) → E → Y := fun z => F z.1
  have hG : ContDiffAt ℝ n (Function.uncurry G) (p,p.2) :=
    h.comp (f := fun w : (X × E) × E => (w.1.1,w.2)) (p,p.2)
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := G) (g := Prod.snd) hG contDiffAt_snd hm

def Small (g : E → ℝ) (u : E) : Prop :=
  ‖g u‖ < 1 ∧ ‖fderiv ℝ g u‖ < 1/8 ∧ ‖fderiv ℝ (fderiv ℝ g) u‖ < 1/2

lemma sphere_estimate {F : X → E → ℝ} (h₀ : F 0 = 0)
    (hd : ∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) p) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ u ∈ Metric.sphere (0 : E) 1, Small (F x) u := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  rw [Metric.mem_sphere,dist_zero_right] at hu
  have hu' : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have h := hd (0,u) hu'
  have h₁ := partial_smooth h (m := 1) (by norm_num)
  have h₂ := partial_smooth h₁ (m := 0) (by norm_num)
  have hz : Small (F 0) u := by
    rw [h₀]
    unfold Small
    rw [fderiv_zero,fderiv_zero,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply]
    have hz : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = (0 : ℝ) := norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)
    exact ⟨by rw [norm_zero]; norm_num,by rw [norm_zero]; norm_num,hz.trans_lt (by norm_num)⟩
  exact (h.continuousAt.norm.eventually (eventually_lt_nhds hz.1)).and
    ((h₁.continuousAt.norm.eventually (eventually_lt_nhds hz.2.1)).and
      (h₂.continuousAt.norm.eventually (eventually_lt_nhds hz.2.2)))

lemma cutoff {V : Set X} (hV : V ∈ 𝓝 (0 : X)) :
    ∃ c : X → X, ContDiff ℝ 2 c ∧ (∀ x, c x ∈ V) ∧ ∀ᶠ x in 𝓝 (0 : X), c x = x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let b : ContDiffBump (0 : X) := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨fun x => b x • x,b.contDiff.smul contDiff_id,?_,?_⟩
  · intro x
    apply hsub
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg b.nonneg]
    by_cases hx : ‖x‖ < r
    · exact (mul_le_of_le_one_left (norm_nonneg x) b.le_one).trans_lt hx
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hx),zero_mul]
      exact hr
  · filter_upwards [Metric.closedBall_mem_nhds (0 : X) b.rIn_pos] with x hx
    rw [b.one_of_mem_closedBall hx,one_smul]

/-- A jointly smooth perturbation near the sphere extends to a family
    of convex shells. Arbitrary controls are cut off outside a fixed ball. -/
lemma ofFamily (F : X → E → ℝ) (h₀ : F 0 = 0)
    (hF : ∀ a, ∀ t : ℝ, 0 ≤ t → ∀ x, F a (t • x) = t^2 * F a x)
    (hc : Continuous (Function.uncurry F))
    (hd : ∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) p) :
    ∃ S : X → Shell, Smooth S ∧ (∀ a x, (S a).H x ≤ 2 * ‖x‖^2) ∧
      (∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (fun z : X × E => (S z.1).H z.2) p) ∧
      ∀ᶠ a in 𝓝 (0 : X), ∀ x, (S a).H x = ‖x‖^2 + F a x := by
  obtain ⟨c,hc',hr,hi⟩ := cutoff (V := {a | ∀ u ∈ Metric.sphere (0 : E) 1, Small (F a) u})
    (sphere_estimate h₀ hd)
  have hb (a : X) (x : E) (hx : ‖x‖ = 1) : Small (F (c a)) x :=
    hr a x (by rw [Metric.mem_sphere,dist_zero_right,hx])
  have hd' (a : X) (x : E) (hx : x ≠ 0) : ContDiffAt ℝ 2 (F (c a)) x :=
    (hd (c a,x) hx).comp (f := fun y => (c a,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  let S := fun a => ofSphere (F (c a)) (hF (c a)) (hd' a)
    (fun x hx => (hb a x hx).1.le) (fun x hx => (hb a x hx).2.1.le)
    (fun x hx => (hb a x hx).2.2.le)
  let A := fun z : X × E => (c z.1,z.2)
  have ha : ContDiff ℝ 2 A := (hc'.comp contDiff_fst).prodMk contDiff_snd
  have hs (p : X × E) (hp : p.2 ≠ 0) :
      ContDiffAt ℝ 2 (fun z : X × E => (S z.1).H z.2) p :=
    (contDiffAt_snd.norm_sq ℝ).add ((hd (A p) hp).comp p ha.contDiffAt)
  refine ⟨S,⟨?_,?_⟩,?_,hs,?_⟩
  · exact (continuous_snd.norm.pow 2).add (hc.comp ha.continuous)
  · intro p hp
    have hn : p.2 ≠ 0 := by
      intro he
      rw [he] at hp
      exact (S p.1).zero_lt.ne hp
    exact (hs p hn).of_le (by norm_num)
  · intro a x
    by_cases hx : x = 0
    · have h := (S a).homog 0 le_rfl 0
      norm_num at h
      simp [hx,h]
    have hp := norm_pos_iff.mpr hx
    have hv := norm_direction hx
    have he : (S a).H (‖x‖⁻¹ • x) ≤ 2 := by
      change ‖‖x‖⁻¹ • x‖^2 + F (c a) (‖x‖⁻¹ • x) ≤ 2
      have hh := (hb a _ hv).1
      rw [Real.norm_eq_abs] at hh
      rw [hv]
      linarith [(abs_lt.mp hh).2]
    rwa [(S a).homog _ (by positivity),inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hp),mul_comm] at he
  · filter_upwards [hi] with a h
    intro x
    change ‖x‖^2 + F (c a) x = _
    rw [h]

end Shell

namespace Shell

def tangent (g : ℝ → E) (t : ℝ) : E := ‖deriv g t‖⁻¹ • deriv g t

lemma tangent_smooth {g : ℝ → E} (hg : ContDiff ℝ 2 g) (hn : ∀ t, deriv g t ≠ 0) :
    ContDiff ℝ 1 (tangent g) := by
  have hd : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) hg
  exact ((hd.norm ℝ hn).inv (fun t => norm_ne_zero_iff.mpr (hn t))).smul hd

lemma tangent_dot {g : ℝ → E} {t : ℝ} (hn : deriv g t ≠ 0) :
    inner ℝ (tangent g t) (deriv g t) = ‖deriv g t‖ := by
  rw [tangent,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hn)]

/-- The determinant of the ray and its derivative is never zero. The
    argument differentiates a vanishing linear functional on the curve,
    avoiding any explicit derivative formula for the implicit radius. -/
lemma curve_regular (S : Shell) {y d u : E} (hy : S.H y < 1)
    (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ u d = 0)
    (hg : Differentiable ℝ (S.curve y d u)) (t : ℝ) :
    deriv (S.curve y d u) t ≠ 0 := by
  let g := S.curve y d u
  let R := fun t => S.radius y (ray d u t)
  let f := fun t => inner ℝ d (g t - y)
  let k := fun t => inner ℝ u (g t - y)
  have hf (s : ℝ) : f s = R s * s := by
    simp only [f,g,R,curve,add_sub_cancel_left,ray,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,hd,one_pow,mul_one,real_inner_comm u d,ho,mul_zero,add_zero]
  have hk (s : ℝ) : k s = R s * (1-s^2) := by
    simp only [k,g,R,curve,add_sub_cancel_left,ray,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,hu,one_pow,mul_one,ho,mul_zero,zero_add]
  have he : (fun s => (1-s^2)*f s - s*k s) = fun _ => (0 : ℝ) := by
    funext s
    rw [hf,hk]
    ring
  intro hz
  have hv : HasDerivAt (fun s => g s - y) 0 t := by
    simpa only [hz] using (hg t).hasDerivAt.sub_const y
  have h₁ : HasDerivAt f 0 t := by
    simpa only [inner_zero_right,inner_zero_left,add_zero] using
      (hasDerivAt_const t d).inner ℝ hv
  have h₂ : HasDerivAt k 0 t := by
    simpa only [inner_zero_right,inner_zero_left,add_zero] using
      (hasDerivAt_const t u).inner ℝ hv
  have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).mul h₁).sub
    ((hasDerivAt_id' t).mul h₂)
  change HasDerivAt (fun s => (1-s^2)*f s - s*k s) _ t at h
  rw [he] at h
  have h' := h.unique (hasDerivAt_const t 0)
  rw [hf,hk] at h'
  have hn : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hd.symm)
  have hm : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hr : 0 < R t := (S.radius_spec hy (ray_ne hn hm ho t)).1
  norm_num at h'
  nlinarith [mul_nonneg hr.le (sq_nonneg t)]

lemma tangent_sphere {g : ℝ → E} (hg : ContDiff ℝ 2 g) (hn : ∀ t, deriv g t ≠ 0)
    (hs : ∀ t, ‖g t‖^2 = 1) (t : ℝ) :
    inner ℝ (deriv (tangent g) t) (g t) < 0 := by
  have hd := hg.differentiable (by norm_num)
  have h₁ : (fun s => inner ℝ (g s) (g s)) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq,hs]
  have h₂ : (fun s => inner ℝ (tangent g s) (g s)) = fun _ => (0 : ℝ) := by
    funext s
    have h := (hd s).hasDerivAt.inner ℝ (hd s).hasDerivAt
    rw [h₁] at h
    have he := h.unique (hasDerivAt_const s 1)
    rw [real_inner_comm (deriv g s) (g s)] at he
    rw [tangent,real_inner_smul_left,show inner ℝ (deriv g s) (g s) = 0 by linarith,mul_zero]
  have h := ((tangent_smooth hg hn).differentiable one_ne_zero t).hasDerivAt.inner ℝ
    (hd t).hasDerivAt
  rw [h₂] at h
  have he := h.unique (hasDerivAt_const t 0)
  rw [tangent_dot (hn t)] at he
  linarith [norm_pos_iff.mpr (hn t)]

def turn (S : Shell) (y d u : E) (t : ℝ) : ℝ :=
  -inner ℝ (deriv (tangent (S.curve y d u)) t) (ray d u t)

lemma turn_sphere (S : Shell) (hs : ∀ x, S.H x = ‖x‖^2)
    {d u : E} (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ u d = 0) (t : ℝ) :
    0 < S.turn 0 d u t := by
  have hn : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hd.symm)
  have hm : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hg : ContDiff ℝ 2 (S.curve 0 d u) := S.curve_smooth S.zero_lt hn hm ho
    (by norm_num) (by
      intro x _
      rw [show S.H = (fun z => ‖z‖^2) from funext hs]
      exact (contDiff_norm_sq ℝ).contDiffAt)
  have he := tangent_sphere hg (S.curve_regular S.zero_lt hd hu ho
    (hg.differentiable (by norm_num))) (fun s =>
      (hs _).symm.trans (S.radius_spec S.zero_lt (ray_ne hn hm ho s)).2) t
  have h := (S.radius_spec S.zero_lt (ray_ne hn hm ho t)).1
  change inner ℝ _ (0 + S.radius 0 (ray d u t) • ray d u t) < 0 at he
  rw [zero_add,real_inner_smul_right] at he
  exact neg_pos.mpr (neg_of_mul_neg_right he h.le)

open scoped ContDiff

lemma deriv_param {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m n : ℕ∞ω} {f : Y → ℝ → E} {p : Y × ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) p) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry fun y => deriv (f y)) p := by
  let G := fun z : Y × ℝ => f z.1
  have hG : ContDiffAt ℝ n (Function.uncurry G) (p,p.2) :=
    hf.comp (f := fun w : (Y × ℝ) × ℝ => (w.1.1,w.2)) (p,p.2)
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f := G) (g := Prod.snd) hG contDiffAt_snd h).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {S : X → Shell}

lemma Smooth.sweep₂ (h : Smooth S)
    (h₂ : ∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (fun z : X × E => (S z.1).H z.2) p) (x : X) (y d u : E) (t : ℝ)
    (hy : (S x).H y < 1) (hd : d ≠ 0) (hu : u ≠ 0) (ho : inner ℝ u d = 0) :
    ContDiffAt ℝ 2 (Shell.sweep S) ((x,y,d,u),t) := by
  let a : Frame X × ℝ → X := fun z => z.1.1
  let b : Frame X × ℝ → E := fun z => z.1.2.1
  let v : Frame X × ℝ → E := fun z => ray z.1.2.2.1 z.1.2.2.2 z.2
  let p : Frame X × ℝ := ((x,y,d,u),t)
  have ha : ContDiff ℝ 2 a := by unfold a; fun_prop
  have hb : ContDiff ℝ 2 b := by unfold b; fun_prop
  have hv : ContDiff ℝ 2 v := by unfold v ray; fun_prop
  have hr : ContDiffAt ℝ 2 (fun z => (S (a z)).radius (b z) (v z)) p := by
    apply radius_smooth (by norm_num) (S ∘ a) b v p
    · have hc : Continuous (fun z => (S (a z)).H (b z)) :=
        h.cont.comp (ha.continuous.prodMk hb.continuous)
      have hp : (S (a p)).H (b p) < 1 := hy
      have hn : v p ≠ 0 := ray_ne hd hu ho t
      exact (hc.continuousAt.eventually (eventually_lt_nhds hp)).and
        (hv.continuous.continuousAt.eventually_ne hn)
    · let g : (Frame X × ℝ) × ℝ → X × E := fun z =>
        (a z.1,b z.1 + z.2 • v z.1)
      let q := (p,(S x).radius y (v p))
      have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
      have he := (S x).radius_spec hy (ray_ne hd hu ho t)
      have hn : (g q).2 ≠ 0 := by
        intro hz
        have he' : (S (g q).1).H (g q).2 = 1 := he.2
        rw [hz] at he'
        exact (S (g q).1).zero_lt.ne he'
      exact (h₂ (g q) hn).comp q hg.contDiffAt
  exact hb.contDiffAt.add (hr.smul hv.contDiffAt)

lemma Smooth.turn_cont (h : Smooth S)
    (h₂ : ∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (fun z : X × E => (S z.1).H z.2) p)
    (x : X) (y d u : E) (t : ℝ) (hy : (S x).H y < 1)
    (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ u d = 0) :
    ContinuousAt (fun z : Frame X × ℝ =>
      (S z.1.1).turn z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) ((x,y,d,u),t) := by
  let g := fun z : Frame X => (S z.1).curve z.2.1 z.2.2.1 z.2.2.2
  let p : Frame X := (x,y,d,u)
  have hn : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hd.symm)
  have hm : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hg : ContDiffAt ℝ 2 (Function.uncurry g) (p,t) := h.sweep₂ h₂ x y d u t hy hn hm ho
  have hj : ContDiff ℝ 1 (g p) := (S x).curve_smooth hy hn hm ho one_ne_zero (by
    intro z hz
    exact (h.edge (x,z) hz).comp (f := fun a => (x,a)) z
      (contDiffAt_const.prodMk contDiffAt_id))
  have hne : deriv (g p) t ≠ 0 :=
    (S x).curve_regular hy hd hu ho (hj.differentiable one_ne_zero) t
  have hD := deriv_param hg (m := 1) (by norm_num)
  have hT : ContDiffAt ℝ 1 (Function.uncurry fun w => tangent (g w)) (p,t) :=
    ((hD.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hD
  have hT' := (deriv_param hT (m := 0) (by norm_num)).continuousAt
  have hv : Continuous (fun z : Frame X × ℝ => ray z.1.2.2.1 z.1.2.2.2 z.2) := by
    unfold ray
    fun_prop
  exact (hT'.inner hv.continuousAt).neg

lemma Smooth.uniform_turn (h : Smooth S)
    (h₂ : ∀ p : X × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (fun z : X × E => (S z.1).H z.2) p)
    (hs : ∀ x, (S 0).H x = ‖x‖^2) :
    ∀ᶠ z in 𝓝 ((0 : X),(0 : E)), ∀ d u : E, ‖d‖ = 1 → ‖u‖ = 1 →
      inner ℝ u d = 0 → ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (S z.1).turn z.2 d u t := by
  let P := fun (z : X × E) (p : (E × E) × ℝ) =>
    0 < (S z.1).turn z.2 p.1.1 p.1.2 p.2
  have he : ∀ᶠ z in 𝓝 ((0 : X),(0 : E)),
      ∀ p ∈ orthFrames ×ˢ Icc (-1 : ℝ) 1, P z p := by
    apply (orthFrames_compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨⟨d,u⟩,t⟩ ⟨⟨hd,hu,ho⟩,_⟩
    let R := fun z : (X × E) × (E × E) × ℝ => ((z.1.1,z.1.2,z.2.1),z.2.2)
    have hr : Continuous R := by unfold R; fun_prop
    have hc := (h.turn_cont h₂ 0 0 d u t (S 0).zero_lt hd hu ho).comp
      (f := R) (x := ((0,0),(d,u),t)) hr.continuousAt
    exact hc.eventually (eventually_gt_nhds ((S 0).turn_sphere hs hd hu ho t))
  filter_upwards [he] with z hz
  intro d u hd hu ho t ht
  exact hz ((d,u),t) ⟨⟨hd,hu,ho⟩,ht⟩

end Shell

namespace Shell

lemma deficit (S : Shell) (hu : ∀ x, S.H x ≤ 2 * ‖x‖^2) {y v : E}
    (hy : S.H y < 1) (hv : v ≠ 0) (hn : ‖v‖ ≤ 2) {r : ℝ} (hr : 0 < r)
    (he : S.H (y + r • v) ≤ 1) :
    1 - S.H (y + r • v) ≤ 32 * (S.radius y v - r) := by
  let R := S.radius y v
  obtain ⟨hR,hR'⟩ : 0 < R ∧ S.H (y + R • v) = 1 := S.radius_spec hy hv
  have h : r ≤ R := by
    by_contra! hh
    have hb := (S.along y v).slope_mono_adjacent (mem_univ _) (mem_univ _) hR hh
    simp only [zero_smul,add_zero,hR',sub_zero] at hb
    exact (div_pos (sub_pos.mpr hy) hR).not_ge (hb.trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr hh.le)))
  rcases h.eq_or_lt with he'|hlt
  · subst r
    change 1 - S.H (y + R • v) ≤ 32 * (R - R)
    rw [hR',sub_self,sub_self,mul_zero]
  have hb := (S.along y v).slope_mono_adjacent (mem_univ _) (mem_univ _) hlt
    (show R < R + 1 by linarith)
  simp only [hR',add_sub_cancel_left,div_one] at hb
  have h₂ : ‖y + (R+1) • v‖ ≤ 4 := by
    rw [add_smul,one_smul,← add_assoc]
    exact (norm_add_le _ _).trans (by linarith [S.outer _ hR'.le])
  have h₃ : S.H (y + (R+1) • v) ≤ 32 :=
    (hu _).trans (by nlinarith [norm_nonneg (y + (R+1) • v)])
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hb.trans (by linarith))

lemma ray_norm {d u : E} (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ‖ray d u t‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hd,hu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [ht.1,ht.2] : 0 ≤ 1-t^2)]
  linarith [abs_le.mpr ht,sq_nonneg t]

lemma gain (S S' : Shell) (hu' : ∀ x, S'.H x ≤ 2 * ‖x‖^2)
    {y d u : E} (hy : S.H y < 1) (hy' : S'.H y < 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (ho : inner ℝ u d = 0) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hp : 0 < S.turn y d u t) (he : S'.H (S.curve y d u t) ≤ 1) :
    S.turn y d u t * (1 - S'.H (S.curve y d u t)) / 32 ≤
      -inner ℝ (deriv (tangent (S.curve y d u)) t)
        (S'.curve y d u t - S.curve y d u t) := by
  have hn : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hd.symm)
  have hm : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hv := ray_ne hn hm ho t
  have hb := S'.deficit hu' hy' hv (ray_norm hd hu ht) (S.radius_spec hy hv).1 he
  have heq : S'.curve y d u t - S.curve y d u t =
      (S'.radius y (ray d u t) - S.radius y (ray d u t)) • ray d u t := by
    rw [curve,curve,add_sub_add_left_eq_sub,sub_smul]
  rw [heq,real_inner_smul_right]
  have hh := mul_le_mul_of_nonneg_left hb hp.le
  unfold turn curve at hh ⊢
  linarith

end Shell

namespace Series

open scoped ContDiff

abbrev Dual := Space →L[ℝ] ℝ

lemma scale_bump (g : E → Dual) (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (r • g) x‖ ≤ δ := by
  have h (k : Fin 3) : ∃ R, ∀ x, ‖iteratedFDeriv ℝ k.val g x‖ ≤ R := by
    have hs : BddAbove (range fun x => ‖iteratedFDeriv ℝ k.val g x‖) := by
      have he : k.val ≤ 2 := by omega
      apply (hg.continuous_iteratedFDeriv (by exact_mod_cast he)).norm.bddAbove_range_of_hasCompactSupport
      exact HasCompactSupport.comp_left (hk.iteratedFDeriv k.val) norm_zero
    obtain ⟨R,hR⟩ := hs
    exact ⟨R,fun x => hR (mem_range_self _)⟩
  choose R hR using h
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image R Finset.univ_nonempty
  let M := max (R j) 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ/M,by positivity,?_⟩
  intro k hk' x
  have hb : ‖iteratedFDeriv ℝ k g x‖ ≤ M :=
    (hR ⟨k,by omega⟩ x).trans ((hj _ (Finset.mem_univ _)).trans (le_max_left _ _))
  rw [iteratedFDeriv_const_smul_apply (a := δ/M) (i := k) (hg.contDiffAt.of_le (by exact_mod_cast hk')),
    norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ/M)).trans_eq
    (div_mul_cancel₀ δ hm.ne')

lemma weights (g : Index → E → Dual) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hk : ∀ i, HasCompactSupport (g i)) :
    ∃ r : Index → ℝ, (∀ i, 0 < r i) ∧
      (∀ x, Summable (fun i => r i • g i x)) ∧
      ContDiff ℝ 2 (fun x => ∑' i, r i • g i x) := by
  obtain ⟨δ,hδ,c,hc,_⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero Index
  have hs := (NNReal.hasSum_coe.2 hc).summable
  choose r hr h using fun i => scale_bump (g i) (hg i) (hk i) (δ := δ i) (hδ i)
  refine ⟨r,hr,?_,?_⟩
  · intro x
    apply Summable.of_norm_bounded hs
    intro i
    simpa only [norm_iteratedFDeriv_zero,Pi.smul_apply] using h i 0 (Nat.zero_le _) x
  · have hcoe : ((2 : ℕ∞) : ℕ∞ω) = 2 := by
      rw [show (2 : ℕ∞) = 1 + 1 by norm_num,WithTop.coe_add,WithTop.coe_one,one_add_one_eq_two]
    have ht := contDiff_tsum (𝕜 := ℝ) (N := 2) (f := fun i => r i • g i)
      (v := fun _ i => (δ i : ℝ)) (fun i => by rw [hcoe]; exact (hg i).const_smul (r i))
      (fun _ _ => hs) (fun k i x h' => h i k (by exact_mod_cast h') x)
    rw [hcoe] at ht
    exact ht

def extension (G : E → Dual) (a : Space) (x : E) : ℝ :=
  ‖x‖^2 * G (‖x‖⁻¹ • x) a

lemma extension_homogeneous (G : E → Dual) (a : Space)
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    extension G a (t • x) = t^2 * extension G a x := by
  rcases ht.eq_or_lt with he|hp
  · simp [← he,extension]
  · simp only [extension,norm_smul,Real.norm_of_nonneg ht,mul_pow,mul_inv_rev,
      mul_smul,inv_smul_smul₀ hp.ne',mul_assoc]

lemma extension_smooth {G : E → Dual} (hg : ContDiff ℝ 2 G)
    (p : Space × E) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (extension G)) p := by
  have hn : ContDiffAt ℝ 2 (fun z : Space × E => ‖z.2‖) p := contDiffAt_snd.norm ℝ hp
  have hu := (hn.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd
  exact (hn.pow 2).mul ((hg.contDiffAt.comp p hu).clm_apply contDiffAt_fst)

lemma extension_cont {G : E → Dual} (hg : ContDiff ℝ 2 G) :
    Continuous (Function.uncurry (extension G)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,x⟩
  by_cases hx : x = 0
  swap
  · exact (extension_smooth hg (a,x) hx).continuousAt
  subst x
  have hk : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hg.continuous.continuousOn
  have bound (v : E) : ‖G (‖v‖⁻¹ • v)‖ ≤ M := by
    apply hM
    rw [Metric.mem_closedBall,dist_zero_right]
    rcases eq_or_ne v 0 with rfl|hv
    · simp
    · exact (Shell.norm_direction hv).le
  have hc : Continuous (fun z : Space × E => ‖z.2‖^2 * (M * ‖z.1‖)) := by fun_prop
  have ht : Tendsto (fun z : Space × E => ‖z.2‖^2 * (M * ‖z.1‖)) (𝓝 (a,0)) (𝓝 0) := by
    simpa using hc.tendsto (a,0)
  rw [ContinuousAt,show Function.uncurry (extension G) (a,0) = 0 by simp [extension]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) ht
  change ‖‖z.2‖^2 * G (‖z.2‖⁻¹ • z.2) z.1‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (((G _).le_opNorm z.1).trans
    (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _))) (sq_nonneg _)

lemma embed_into {V : Set Space} (hv : V ∈ 𝓝 (0 : Space)) :
    ∃ r : Index → ℝ≥0, (∀ i, 0 < r i) ∧ Summable (fun i => (r i : ℝ)) ∧
      ∀ v : Controls, embed r v ∈ V := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hv
  let e : ℝ≥0 := ⟨ε,hε.le⟩
  have he : 0 < e := hε
  obtain ⟨r,hr,c,hc,hce⟩ := NNReal.exists_pos_sum_of_countable he.ne' Index
  have hs := NNReal.hasSum_coe.2 hc
  refine ⟨r,hr,hs.summable,fun v => hsub ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (embed_small hs.summable v).trans_lt (hs.tsum_eq.trans_lt (NNReal.coe_lt_coe.mpr hce))

def slot (v : Controls) (i : Index) (t : ℝ) : Controls :=
  Function.update v i.1 (Function.update (v i.1) i.2 t)

lemma slot_eq (v : Controls) (i : Index) (t : ℝ) :
    slot v i t i.1 i.2 = t := by simp [slot]

lemma slot_other (v : Controls) (i j : Index) (t : ℝ) (hne : j ≠ i) :
    slot v i t j.1 j.2 = v j.1 j.2 := by
  by_cases h : j.1 = i.1
  · have h' : j.2 ≠ i.2 := fun he => hne (Prod.ext h he)
    simp [slot,h,h']
  · simp [slot,h]

lemma embed_slot {s : Index → ℝ≥0} (hs : Summable (fun i => (s i : ℝ)))
    (v : Controls) (i : Index) :
    ContDiff ℝ 2 (fun t => embed s (slot v i t)) := by
  have h : (fun t => embed s (slot v i t)) = fun t =>
      embed s v + inject i ((s i : ℝ) * (clip t - clip (v i.1 i.2))) := by
    funext t
    apply lp.ext
    funext j
    change coord j (embed s (slot v i t)) = coord j (embed s v + _)
    rw [map_add,embed_coord hs,embed_coord hs]
    by_cases hj : j = i
    · subst j
      rw [slot_eq]
      have he (r : ℝ) : coord i (inject i r) = r := lp.single_apply_self (E := fun _ : Index => ℝ) 2 i r
      rw [he]
      ring
    · have he (r : ℝ) : coord j (inject i r) = 0 := lp.single_apply_ne (E := fun _ : Index => ℝ) 2 i r hj
      rw [slot_other v i j t hj,he,add_zero]
  rw [h]
  have hc : ContDiff ℝ 2 clip := Real.contDiff_arctan.div_const _
  exact contDiff_const.add ((inject i).contDiff.comp
    (contDiff_const.mul (hc.sub contDiff_const)))

def scalar (w : Index → ℝ) (v : Controls) (b : Index → E → ℝ) (x : E) (i : Index) :=
  w i * clip (v i.1 i.2) * b i x

/-- Smooth shells that realize independent controls for prescribed smooth
    profiles on the unit sphere, with a common bound on special-line offsets. -/
structure Response (b : Index → E → ℝ) (δ : ℝ) where
  S : Space → Shell
  a : Controls → Space
  ha : Continuous a
  slot_smooth : ∀ v i, ContDiff ℝ 2 (fun t => a (slot v i t))
  smooth : Shell.Smooth S
  reg : ∀ p : Space × E, p.2 ≠ 0 → ContDiffAt ℝ 2 (fun z : Space × E => (S z.1).H z.2) p
  upper : ∀ t x, (S t).H x ≤ 2 * ‖x‖^2
  ρ : ℝ
  rho_pos : 0 < ρ
  rho_le : ρ ≤ δ
  offset : ∀ v p q, IsSpecialChord (S (a v)).body p q → ‖proj (p,q) p‖ < ρ/2
  turn : ∀ v y, ‖y‖ < ρ → ∀ d u : E, ‖d‖ = 1 → ‖u‖ = 1 →
    inner ℝ u d = 0 → ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (S (a v)).turn y d u t
  w : Index → ℝ
  pos : ∀ i, 0 < w i
  formula : ∀ v x, ‖x‖ = 1 → HasSum (scalar w v b x) (1 - (S (a v)).H x)

set_option maxHeartbeats 1600000 in
lemma response (b : Index → E → ℝ) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (hk : ∀ i, HasCompactSupport (b i)) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Response b δ) := by
  let g := fun i => fun x => b i x • (-coord i)
  have hg (i) : ContDiff ℝ 2 (g i) := (hb i).smul contDiff_const
  have hgc (i) : HasCompactSupport (g i) :=
    HasCompactSupport.smul_right (f' := fun _ => -coord i) (hk i)
  obtain ⟨r,hr,hs,hG⟩ := weights g hg hgc
  let G := fun x => ∑' i, r i • g i x
  obtain ⟨S,hS,hupper,h₂,he⟩ := Shell.ofFamily (extension G)
    (by ext x; simp [extension]) (extension_homogeneous G)
    (extension_cont hG) (extension_smooth hG)
  have hsym : ∀ x, (S 0).H (-x) = (S 0).H x := by
    intro x
    simp only [he.self_of_nhds,extension,map_zero,mul_zero,norm_neg]
  have hsph (x : E) : (S 0).H x = ‖x‖^2 := by
    simp only [he.self_of_nhds,extension,map_zero,mul_zero,add_zero]
  have ht := hS.uniform_turn h₂ hsph
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  have hh := he.and ((hS.uniform_offset 0 hsym (half_pos hρ)).and (show ∀ᶠ a in 𝓝 (0 : Space), a ∈ U from hU))
  obtain ⟨s,hp,hss,hm⟩ := embed_into (V := {a | (∀ x, (S a).H x = ‖x‖^2 + extension G a x) ∧
    (∀ p q, IsSpecialChord (S a).body p q → ‖proj (p,q) p‖ < ρ/2) ∧ a ∈ U}) hh
  let w := fun i => r i * (s i : ℝ)
  refine ⟨⟨S,embed s,embed_cont hss,embed_slot hss,hS,h₂,hupper,ρ,hρ,min_le_left _ _,
    fun v => (hm v).2.1,?_,w,fun i => mul_pos (hr i) (hp i),?_⟩⟩
  · intro v y hy
    have hmem : y ∈ V := hsub (by
      rw [Metric.mem_ball,dist_zero_right]
      exact hy.trans_le (min_le_right _ _))
    have ht' := @hUV (embed s v,y) ⟨(hm v).2.2,hmem⟩
    change ∀ d u : E, ‖d‖ = 1 → ‖u‖ = 1 → inner ℝ u d = 0 →
      ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (S (embed s v)).turn y d u t at ht'
    exact ht'
  intro v x hx
  have hsum := ((ContinuousLinearMap.apply ℝ ℝ (embed s v)).hasSum (hs x).hasSum).neg
  have heq : scalar w v b x =
      fun i => -(ContinuousLinearMap.apply ℝ ℝ (embed s v) (r i • g i x)) := by
    funext i
    simp only [scalar,w,g,ContinuousLinearMap.apply_apply,smul_apply,
      neg_apply,smul_eq_mul,embed_coord hss]
    ring
  rw [heq,(hm v).1 x,extension,hx,one_pow,inv_one,one_smul,one_mul,
    show 1 - (1 + G x (embed s v)) = -(G x (embed s v)) by ring]
  exact hsum

end Series

namespace Series.Response

variable {b : Index → E → ℝ} {δ : ℝ} (R : Response b δ)

def body (v : Controls) := (R.S (R.a v)).body

lemma body_regular (hδ : δ ≤ 1/2) (K : Set Endpoints) (hd : ∀ z ∈ K, z.1 ≠ z.2)
    (hy : ∀ z ∈ K, ‖proj z z.1‖ < R.ρ) : Regular R.body K := by
  let k := fun z : K => -(inner ℝ z.val.1 (z.val.2-z.val.1) /
    inner ℝ (z.val.2-z.val.1) (z.val.2-z.val.1))
  have hc : Continuous k := by
    have h : Continuous (fun z : K => z.val.2-z.val.1) := by fun_prop
    exact ((continuous_subtype_val.fst.inner h).div (h.inner h) (fun z =>
      (real_inner_self_pos.mpr (sub_ne_zero.mpr (hd z.val z.property).symm)).ne')).neg
  apply R.smooth.regular R.ha k hc hd
  intro v z
  unfold k
  rw [neg_smul,← sub_eq_add_neg]
  change (R.S (R.a v)).H (proj z.val z.val.1) < 1
  apply lt_of_le_of_lt (R.upper _ _)
  have h := (hy z.val z.property).trans_le (R.rho_le.trans hδ)
  nlinarith [norm_nonneg (proj z.val z.val.1)]

lemma slot_diff (v : Controls) (i : Index) (s t : ℝ) (x : E) (hx : ‖x‖ = 1) :
    (R.S (R.a (slot v i s))).H x - (R.S (R.a (slot v i t))).H x =
      R.w i * (clip t - clip s) * b i x := by
  have ha := (R.formula (slot v i t) x hx).sub (R.formula (slot v i s) x hx)
  have hsingle := hasSum_single (f := fun j =>
    scalar R.w (slot v i t) b x j - scalar R.w (slot v i s) b x j) i (by
      intro j hj
      simp only [scalar,slot_other v i j _ hj,sub_self])
  have he := ha.unique hsingle
  simp only [scalar,slot_eq] at he
  linarith

lemma agree (v v' : Controls) (x : E) (hx : ‖x‖ = 1)
    (h : ∀ i, v i.1 i.2 = v' i.1 i.2 ∨ b i x = 0) :
    (R.S (R.a v)).H x = (R.S (R.a v')).H x := by
  have he : scalar R.w v b x = scalar R.w v' b x := by
    funext i
    unfold scalar
    rcases h i with hi|hi
    · rw [hi]
    · rw [hi,mul_zero,mul_zero]
  have ha := R.formula v x hx
  rw [he] at ha
  linarith [ha.unique (R.formula v' x hx)]

lemma round (v : Controls) (x : E) (hx : ‖x‖ = 1) (h : ∀ i, b i x = 0) :
    (R.S (R.a v)).H x = 1 := by
  have he : scalar R.w v b x = 0 := by funext i; simp [scalar,h]
  have ha := R.formula v x hx
  rw [he] at ha
  exact (sub_eq_zero.mp (ha.unique hasSum_zero)).symm

end Series.Response

/-- A Baire family with n retained axes. K covers the remaining
    candidate pairs and may omit pairs ruled out uniformly. -/
structure Design (n : ℕ) where
  C : Controls → Set E
  solid : ∀ x, IsConvexSolid (C x)
  a : Fin n → E
  sep : ∀ i j, a i = a j ∨ a i = -a j → i = j
  ends : ∀ x i, a i ∈ frontier (C x) ∧ -a i ∈ frontier (C x) ∧ a i ≠ -a i
  keep : ∀ x i,
    (∀ z, (Submodule.span ℝ {a i}).reflection z ∈ C x ↔ z ∈ C x) ∨
    (∀ u : E, u ≠ 0 → inner ℝ u (-a i - a i) = 0 →
      Matched (arc (C x) (a i) (-a i) u) (arc (C x) (a i) (-a i) (-u)))
  K : ℕ → Set Endpoints
  cover : ∀ x p q, IsSpecialChord (C x) p q →
    (∃ i, s(p,q) = s(a i,-a i)) ∨ ∃ k, (p,q) ∈ K k
  compact : ∀ k, IsCompact (K k)
  regular : ∀ k, Regular C (K k)
  blocks : ∀ k v, Nonempty (Block C (K k) k v)

lemma Design.special {n : ℕ} (D : Design n) (x : Controls) (i : Fin n) :
    IsSpecialChord (D.C x) (D.a i) (-D.a i) := by
  obtain ⟨hp,hq,hne⟩ := D.ends x i
  rcases D.keep x i with h|h
  · exact axis_special hp hq hne h
  · exact special_of_matched hp hq hne h

theorem Design.realize {n : ℕ} (D : Design n) :
    ∃ C : Set E, IsConvexSolid C ∧ (specialChords C).encard = n := by
  have hg : Dense (⋂ k, (bad D.C (D.K k))ᶜ) :=
    dense_iInter_of_isOpen (fun k => (closed_bad (D.compact k) (D.regular k).closed).isOpen_compl)
      (fun k => dense_avoid (vary_blocks (D.blocks k)))
  obtain ⟨x,hx⟩ := hg.nonempty
  refine ⟨D.C x,D.solid x,count_special D.a D.sep (D.special x) ?_⟩
  intro p q h
  rcases D.cover x p q h with ha|⟨k,hk⟩
  · exact ha
  · exact False.elim ((mem_iInter.mp hx k) ⟨(p,q),hk,h⟩)


namespace Series

open Shell
open scoped ContDiff

def unit (x : E) := ‖x‖⁻¹ • x
def foot (z : Endpoints) := proj z z.1
def dir (z : Endpoints) := unit (z.2-z.1)

lemma unit_ne {x : E} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_eq h.symm)

lemma smooth_unit {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 2 unit x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

lemma smooth_dir {z : Endpoints} (hz : z.1 ≠ z.2) : ContDiffAt ℝ 2 dir z :=
  (smooth_unit (sub_ne_zero.mpr hz.symm)).comp (f := fun p : Endpoints => p.2-p.1)
    z (contDiffAt_snd.sub contDiffAt_fst)

lemma smooth_foot {z : Endpoints} (hz : z.1 ≠ z.2) : ContDiffAt ℝ 2 foot z := by
  have h : ContDiffAt ℝ 2 (fun p : Endpoints => p.2-p.1) z :=
    contDiffAt_snd.sub contDiffAt_fst
  exact contDiffAt_fst.sub (((contDiffAt_fst.inner ℝ h).div (h.inner ℝ h)
    (real_inner_self_pos.mpr (sub_ne_zero.mpr hz.symm)).ne').smul h)

lemma half_foot {z : Endpoints} (hz : z.1 ≠ z.2) (u : E) :
    halfPlane z.1 z.2 u = halfPlane (foot z) (foot z + dir z) u := by
  let v := z.2-z.1
  let α := inner ℝ z.1 v / inner ℝ v v
  have eq : foot z = z.1 - α • v := rfl
  have hd : dir z = ‖v‖⁻¹ • v := rfl
  have he : ‖v‖ • dir z = v := smul_inv_smul₀
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)) _
  ext x
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    refine ⟨(a+α)*‖v‖,b,hb,?_⟩
    rw [add_sub_cancel_left,mul_smul,he,eq]
    change z.1 + a • v + b • u = _
    module
  · rintro ⟨a,b,hb,rfl⟩
    refine ⟨a*‖v‖⁻¹-α,b,hb,?_⟩
    rw [add_sub_cancel_left,hd,eq]
    unfold v
    module

lemma foot_mem (z : Endpoints) (u : E) : foot z ∈ plane z.1 z.2 u :=
  ⟨-(inner ℝ z.1 (z.2-z.1) / inner ℝ (z.2-z.1) (z.2-z.1)),0,by
    rw [neg_smul,← sub_eq_add_neg,zero_smul,add_zero]; rfl⟩

lemma arc_foot (S : Shell) {z : Endpoints} (hz : z.1 ≠ z.2) (hy : S.H (foot z) < 1)
    {u : E} (hu : ‖u‖ = 1) (ho : inner ℝ u (dir z) = 0) :
    arc S.body z.1 z.2 u = S.curve (foot z) (dir z) u '' Ioo (-1 : ℝ) 1 := by
  have hd := unit_ne (norm_direction (sub_ne_zero.mpr hz.symm))
  have hp : foot z ∈ plane (foot z) (foot z + dir z) u := ⟨0,0,by simp⟩
  rw [arc_eq S.solid (S.inside hy) (foot_mem z u),half_foot hz,
    ← arc_eq S.solid (S.inside hy) hp]
  simpa only [add_sub_cancel_left,zero_smul,add_zero] using S.curve_image
    (p := foot z) (q := foot z + dir z) (k := 0) (by simpa using hy)
    (by rw [add_sub_cancel_left]; exact hd) (unit_ne hu)
    (by rw [add_sub_cancel_left]; exact ho)

/-- A uniform continuous lower bound with positive integral, obtained
    solely from positivity at a common parameter. -/
lemma lower_weight {Y : Type} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    {g : Y → ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hc : ∀ y ∈ K, ContinuousAt (Function.uncurry g) (y,t))
    (hp : ∀ y ∈ K, 0 < g y t)
    (hn : ∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ g y s) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (0 < ∫ s in (-1 : ℝ)..1, w s) ∧
      ∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1, w s ≤ g y s := by
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), ∀ y ∈ K, p.1 < g y p.2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    have ha : ContinuousAt (fun z : (ℝ × ℝ) × Y => g z.2 z.1.2) ((0,t),y) :=
      (hc y hy).comp (x := ((0,t),y)) (f := fun z : (ℝ × ℝ) × Y => (z.2,z.1.2))
        (continuous_snd.prodMk continuous_fst.snd).continuousAt
    exact (continuous_fst.fst.continuousAt.eventually_lt ha (hp y hy))
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp he
  let w := fun s => max (ε/2 - dist s t) 0
  have hw : Continuous w := by unfold w; fun_prop
  refine ⟨w,hw,intervalIntegral.integral_pos (by norm_num) hw.continuousOn
    (fun s _ => le_max_right _ _) ⟨t,ht,?_⟩,?_⟩
  · unfold w
    rw [dist_self,sub_zero]
    exact lt_max_of_lt_left (by positivity)
  intro y hy s hs
  refine max_le ?_ (hn y hy s hs)
  by_cases hh : dist s t < ε
  · have hb : (ε/2,s) ∈ Metric.ball ((0 : ℝ),t) ε := by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (by simp only [dist_zero_right,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < ε/2)]; linarith) hh
    exact (sub_le_self _ dist_nonneg).trans (h hb y hy).le
  · exact (show ε/2 - dist s t ≤ 0 by linarith).trans (hn y hy s hs)

def Through (B : E → ℝ) (y d u : E) (t : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ r : ℝ, 0 < r → 1/2 ≤ ‖y + r • ray d u t‖ →
    P (B (unit (y + r • ray d u t)))

structure Window (B : Fin 7 → E → ℝ) (i : Fin 7) (t : ℝ) (y d u : E) : Prop where
  norm : ‖u‖ = 1
  perp : inner ℝ u d = 0
  bright : Through (B i) y d u t (0 < ·)
  dark : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, Through (B j) y d (-u) s (· = 0)
  other : ∀ j, j ≠ i → ∀ s ∈ Icc (-1 : ℝ) 1, Through (B j) y d u s (· = 0)

structure Chart (B : Fin 7 → E → ℝ) (K : Set Endpoints) (i : Fin 7) where
  u : Endpoints → E
  smooth : ∀ z ∈ K, ContDiffAt ℝ 2 u z
  t : ℝ
  ht : t ∈ Icc (-1 : ℝ) 1
  win : ∀ z ∈ K, Window B i t (foot z) (dir z) (u z)

namespace Response

variable {b : Index → E → ℝ} {δ : ℝ} (R : Response b δ)

def sh (v : Controls) := R.S (R.a v)

lemma expand (v : Controls) (x : E) (hx : x ≠ 0) :
    (R.sh v).H x = ‖x‖^2 * (R.sh v).H (unit x) := by
  rw [← (R.sh v).homog _ (norm_nonneg _),unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

lemma small (hδ : δ ≤ 1/2) {y : E} (hy : ‖y‖ < R.ρ) (v : Controls) :
    (R.sh v).H y < 1 := by
  have h := hy.trans_le (R.rho_le.trans hδ)
  exact (R.upper _ _).trans_lt (by nlinarith [norm_nonneg y])

lemma big {v : Controls} {x : E} (hx : (R.sh v).H x = 1) : 1/2 ≤ ‖x‖ := by
  have h : 1 ≤ 2 * ‖x‖^2 := hx.ge.trans (R.upper _ _)
  nlinarith [norm_nonneg x]

lemma nz {v : Controls} {x : E} (hx : (R.sh v).H x = 1) : x ≠ 0 := by
  intro he
  rw [he] at hx
  exact (R.sh v).zero_lt.ne hx

lemma point_eq {v v' : Controls} {y d u : E} (hy : (R.sh v).H y < 1)
    (hy' : (R.sh v').H y < 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ u d = 0)
    (t : ℝ) (h : ∀ j : Index, v j.1 j.2 = v' j.1 j.2 ∨ Through (b j) y d u t (· = 0)) :
    (R.sh v).curve y d u t = (R.sh v').curve y d u t := by
  have hn := ray_ne (unit_ne hd) (unit_ne hu) ho t
  have hw := (R.sh v).radius_spec hy hn
  have hw' := (R.sh v').radius_spec hy' hn
  let x := (R.sh v).curve y d u t
  have he : (R.sh v).H x = 1 := hw.2
  have ha : (R.sh v').H x = 1 := by
    have hz := R.nz he
    have hh : (R.sh v).H (unit x) = (R.sh v').H (unit x) :=
      R.agree v v' _ (norm_direction hz) (fun j => (h j).imp_right
        (fun hj => hj _ hw.1 (R.big he)))
    rw [R.expand _ x hz,← hh,← R.expand _ x hz,he]
  rw [curve,curve,(R.sh v').level_unique hy' hw.1 hw'.1 ha hw'.2]

lemma edge_smooth (v : Controls) (x : E) (hx : (R.sh v).H x = 1) :
    ContDiffAt ℝ 2 (R.sh v).H x :=
  (R.reg (R.a v,x) (R.nz hx)).comp (f := fun z => (R.a v,z)) x
    (contDiffAt_const.prodMk contDiffAt_id)

lemma side {v v' : Controls} {z : Endpoints} (hz : z.1 ≠ z.2)
    (hy : (R.sh v).H (foot z) < 1) (hy' : (R.sh v').H (foot z) < 1)
    {u : E} (hu : ‖u‖ = 1) (ho : inner ℝ u (dir z) = 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j : Index, v j.1 j.2 = v' j.1 j.2 ∨
      Through (b j) (foot z) (dir z) u t (· = 0)) :
    (Measure.hausdorffMeasure 1 (arc (R.body v) z.1 z.2 u)).toReal =
      speedIntegral ((R.sh v').curve (foot z) (dir z) u) := by
  have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr hz.symm)
  have hg := (R.sh v').curve_smooth hy' (unit_ne hd) (unit_ne hu) ho
    (by norm_num : (2 : ℕ∞ω) ≠ 0) (R.edge_smooth v')
  have hg' : ContDiff ℝ 1 ((R.sh v').curve (foot z) (dir z) u) := hg.of_le (by norm_num)
  obtain ⟨_,hl⟩ := hg'.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  obtain ⟨hf,hc⟩ := contDiff_one_iff_deriv.mp hg'
  have he : (R.sh v).curve (foot z) (dir z) u '' Ioo (-1 : ℝ) 1 =
      (R.sh v').curve (foot z) (dir z) u '' Ioo (-1 : ℝ) 1 :=
    Set.EqOn.image_eq (fun t ht => R.point_eq hy hy' hd hu ho t (h t (Ioo_subset_Icc_self ht)))
  change (Measure.hausdorffMeasure 1 (arc (R.sh v).body _ _ _)).toReal = _
  rw [arc_foot _ hz hy hu ho,he,measure_open_image]
  exact pathLen_integral (by norm_num) hl
    ((R.sh v').curve_inj hy' (unit_ne hd) (unit_ne hu) ho) hf hc

def track (v : Controls) (i : Index) (u : Endpoints → E) (p : (Endpoints × ℝ) × ℝ) :=
  (R.sh (slot v i p.1.2)).curve (foot p.1.1) (dir p.1.1) (u p.1.1) p.2

def mount (v : Controls) (i : Index) (u : Endpoints → E) (p : (Endpoints × ℝ) × ℝ) :
    Frame Space × ℝ :=
  ((R.a (slot v i p.1.2),foot p.1.1,dir p.1.1,u p.1.1),p.2)

lemma mount_smooth (v : Controls) (i : Index) {u : Endpoints → E} {z : Endpoints}
    (hz : z.1 ≠ z.2) (hu : ContDiffAt ℝ 2 u z) (s t : ℝ) :
    ContDiffAt ℝ 2 (R.mount v i u) ((z,s),t) := by
  have hf := (smooth_foot hz).prodMk ((smooth_dir hz).prodMk hu)
  have h₁ : ContDiffAt ℝ 2 (fun p : (Endpoints × ℝ) × ℝ => p.1.2) ((z,s),t) := contDiffAt_fst.snd
  have h₂ : ContDiffAt ℝ 2 (fun p : (Endpoints × ℝ) × ℝ => p.1.1) ((z,s),t) := contDiffAt_fst.fst
  exact (((R.slot_smooth v i).contDiffAt.comp _ h₁).prodMk
    (hf.comp (f := fun p : (Endpoints × ℝ) × ℝ => p.1.1) _ h₂)).prodMk contDiffAt_snd

lemma track_smooth (v : Controls) (i : Index) {u : Endpoints → E} {z : Endpoints}
    (hz : z.1 ≠ z.2) (hy : ∀ w, (R.sh w).H (foot z) < 1)
    (hs : ContDiffAt ℝ 2 u z) (hu : ‖u z‖ = 1) (ho : inner ℝ (u z) (dir z) = 0)
    (s t : ℝ) : ContDiffAt ℝ 2 (R.track v i u) ((z,s),t) := by
  have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr hz.symm)
  exact (R.smooth.sweep₂ R.reg (R.a (slot v i s)) _ _ _ t (hy _) (unit_ne hd)
    (unit_ne hu) ho).comp (f := R.mount v i u) ((z,s),t) (R.mount_smooth v i hz hs s t)

def density (v : Controls) (i : Index) (u : Endpoints → E) (p : Endpoints × ℝ) (t : ℝ) :=
  (R.sh (slot v i p.2)).turn (foot p.1) (dir p.1) (u p.1) t *
    (‖R.track v i u (p,t)‖^2 * (R.w i * b i (unit (R.track v i u (p,t))))) / 32

lemma clip_lower (c : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Metric.ball c 1, ∀ r ∈ Metric.ball c 1, s ≤ r →
      L * (r-s) ≤ clip r - clip s := by
  have hc : ContDiff ℝ 1 clip := Real.contDiff_arctan.div_const _
  obtain ⟨hd,hg⟩ := contDiff_one_iff_deriv.mp hc
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall c 1).exists_isMinOn
    ⟨c,Metric.mem_closedBall_self zero_le_one⟩ hg.continuousOn
  refine ⟨_,clip_deriv x,?_⟩
  intro s hs r hr h
  exact (convex_closedBall c 1).mul_sub_le_image_sub_of_le_deriv hc.continuous.continuousOn
    hd.differentiableOn (fun t ht => hx (interior_subset ht)) s
    (Metric.ball_subset_closedBall hs) r (Metric.ball_subset_closedBall hr) h

lemma density_cont (v : Controls) (i : Index) {u : Endpoints → E} {z : Endpoints}
    (hz : z.1 ≠ z.2) (hy : ∀ w, (R.sh w).H (foot z) < 1)
    (hs : ContDiffAt ℝ 2 u z) (hu : ‖u z‖ = 1) (ho : inner ℝ (u z) (dir z) = 0)
    (hb : Continuous (b i)) (s t : ℝ) :
    ContinuousAt (Function.uncurry (R.density v i u)) ((z,s),t) := by
  have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr hz.symm)
  have hm := (R.mount_smooth v i hz hs s t).continuousAt
  have hc := (R.smooth.turn_cont R.reg (R.a (slot v i s)) _ _ _ t (hy _) hd hu ho).comp
    (f := R.mount v i u) (x := ((z,s),t)) hm
  have ht := (R.track_smooth v i hz hy hs hu ho s t).continuousAt
  have he : (R.sh (slot v i s)).H (R.track v i u ((z,s),t)) = 1 :=
    ((R.sh (slot v i s)).radius_spec (hy _) (ray_ne (unit_ne hd) (unit_ne hu) ho t)).2
  have hx := (smooth_unit (R.nz he)).continuousAt.comp (f := R.track v i u) ht
  exact (hc.mul ((ht.norm.pow 2).mul (continuousAt_const.mul
    (hb.continuousAt.comp hx)))).div_const _

lemma positive_density (v : Controls) (i : Index) {u : Endpoints → E} {z : Endpoints}
    (hz : z.1 ≠ z.2) (hδ : δ ≤ 1/2) (hy : ‖foot z‖ < R.ρ)
    (hu : ‖u z‖ = 1) (ho : inner ℝ (u z) (dir z) = 0) (s t : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hb : Through (b i) (foot z) (dir z) (u z) t (0 < ·)) :
    0 < R.density v i u (z,s) t := by
  have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr hz.symm)
  have he := (R.sh (slot v i s)).radius_spec (R.small hδ hy _)
    (ray_ne (unit_ne hd) (unit_ne hu) ho t)
  exact div_pos (mul_pos (R.turn _ _ hy _ _ hd hu ho t ht)
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (R.nz he.2)))
      (mul_pos (R.pos i) (hb _ he.1 (R.big he.2))))) (by norm_num)

lemma density_gain (v : Controls) (i : Index) {u : Endpoints → E} {z : Endpoints}
    (hz : z.1 ≠ z.2) (hδ : δ ≤ 1/2) (hy : ‖foot z‖ < R.ρ)
    (hu : ‖u z‖ = 1) (ho : inner ℝ (u z) (dir z) = 0) (hb : ∀ x, 0 ≤ b i x)
    (s r : ℝ) (hsr : clip s ≤ clip r) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ R.density v i u (z,s) t ∧
    (clip r - clip s) * R.density v i u (z,s) t ≤
      -inner ℝ (deriv (tangent (fun a => R.track v i u ((z,s),a))) t)
        (R.track v i u ((z,r),t) - R.track v i u ((z,s),t)) := by
  let S := R.sh (slot v i s)
  let S' := R.sh (slot v i r)
  let x := S.curve (foot z) (dir z) (u z) t
  have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr hz.symm)
  have he : S.H x = 1 := (S.radius_spec (R.small hδ hy _)
    (ray_ne (unit_ne hd) (unit_ne hu) ho t)).2
  have hh : 1 - S'.H x = ‖x‖^2 * (R.w i * (clip r - clip s) * b i (unit x)) := by
    have h := R.slot_diff v i s r (unit x) (norm_direction (R.nz he))
    rw [← he,R.expand (slot v i s) x (R.nz he),R.expand (slot v i r) x (R.nz he),← mul_sub]
    exact congrArg (‖x‖^2 * ·) h
  have hle : S'.H x ≤ 1 := by
    rw [← sub_nonneg,hh]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (R.pos i).le
      (sub_nonneg.mpr hsr)) (hb _))
  have hp : 0 < S.turn (foot z) (dir z) (u z) t := R.turn _ _ hy _ _ hd hu ho t ht
  have hg := S.gain S' (R.upper _) (R.small hδ hy _) (R.small hδ hy _) hd hu ho ht hp hle
  constructor
  · exact div_nonneg (mul_nonneg hp.le (mul_nonneg (sq_nonneg _)
      (mul_nonneg (R.pos i).le (hb _)))) (by norm_num)
  · refine le_trans ?_ hg
    change (clip r - clip s) * (S.turn (foot z) (dir z) (u z) t *
      (‖x‖^2 * (R.w i * b i (unit x))) / 32) ≤
      S.turn (foot z) (dir z) (u z) t * (1 - S'.H x) / 32
    rw [hh]
    exact le_of_eq (by ring)

lemma make_test {k : ℕ} {K : Set Endpoints} (hK : IsCompact K)
    (hz : ∀ z ∈ K, z.1 ≠ z.2) (hδ : δ ≤ 1/2) (hy : ∀ z ∈ K, ‖foot z‖ < R.ρ)
    (hb : ∀ i, Continuous (b i)) (hn : ∀ i x, 0 ≤ b i x)
    (v : Controls) (i : Fin 7) (C : Chart (fun j => b (k,j)) K i) :
    ∃ A : ArcTest K (v k i), ∀ z ∈ K, ∀ a : Param,
      diff (R.body (changeBlock v k a)) z (C.u z) = A.value z (a i) := by
  let j := (k,i)
  let P := R.track v j C.u
  let N := fun p : Endpoints × ℝ => R.track v j (fun z => -C.u z) ((p.1,0),p.2)
  have hc (z) (h : z ∈ K) := R.small hδ (hy z h)
  have hw (z) (h : z ∈ K) := C.win z h
  have hp (z) (h : z ∈ K) := R.track_smooth v j (hz z h) (hc z h)
    (C.smooth z h) (hw z h).norm (hw z h).perp
  have hN (z) (h : z ∈ K) (t : ℝ) : ContDiffAt ℝ 2 N (z,t) := by
    have ht := R.track_smooth v j (u := fun z => -C.u z) (hz z h) (hc z h)
      (C.smooth z h).neg (by rw [norm_neg,(hw z h).norm])
      (by rw [inner_neg_left,(hw z h).perp,neg_zero]) 0 t
    exact ht.comp (f := fun p : Endpoints × ℝ => ((p.1,0),p.2)) (z,t)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have hends (z) (h : z ∈ K) (s r : ℝ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
      (he : t^2 = 1) : P ((z,r),t) = P ((z,s),t) := by
    have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr (hz z h).symm)
    apply R.point_eq (hc z h (slot v j r)) (hc z h (slot v j s)) hd
      (hw z h).norm (hw z h).perp
    intro l
    by_cases hl : l = j
    · subst l
      right
      simpa only [Through,ray,he,sub_self,zero_smul] using (hw z h).dark i t ht
    · exact Or.inl ((slot_other v j l r hl).trans (slot_other v j l s hl).symm)
  obtain ⟨w,hcont,hmass,hl⟩ := lower_weight
    (hK.prod (isCompact_closedBall (v k i) 1)) (g := R.density v j C.u) C.ht
    (fun p h => R.density_cont v j (hz _ h.1) (hc _ h.1) (C.smooth _ h.1)
      (hw _ h.1).norm (hw _ h.1).perp (hb j) p.2 C.t)
    (fun p h => R.positive_density v j (hz _ h.1) hδ (hy _ h.1)
      (hw _ h.1).norm (hw _ h.1).perp p.2 C.t C.ht (hw _ h.1).bright)
    (fun p h t ht => (R.density_gain v j (hz _ h.1) hδ (hy _ h.1)
      (hw _ h.1).norm (hw _ h.1).perp (hn j) p.2 p.2 le_rfl t ht).1)
  obtain ⟨L,hL,hclip⟩ := clip_lower (v k i)
  refine ⟨⟨P,N,hp,hN,fun z h s r =>
    ⟨hends z h s r _ (by constructor <;> norm_num) (by norm_num),
     hends z h s r _ (by constructor <;> norm_num) (by norm_num)⟩,
    fun t => L*w t,continuous_const.mul hcont,?_,?_⟩,?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_pos hL hmass
  · intro z h s hs r hr hsr
    let S := R.sh (slot v j s)
    have hd : ‖dir z‖ = 1 := norm_direction (sub_ne_zero.mpr (hz z h).symm)
    have hg := S.curve_smooth (hc z h _) (unit_ne hd) (unit_ne (hw z h).norm)
      (hw z h).perp (by norm_num : (2 : ℕ∞ω) ≠ 0) (R.edge_smooth _)
    have hne := S.curve_regular (hc z h _) hd (hw z h).norm (hw z h).perp
      (hg.differentiable (by norm_num))
    refine ⟨_,tangent_smooth hg hne,fun t ht => ⟨norm_direction (hne t),tangent_dot (hne t),?_⟩⟩
    have ha := hclip s hs r hr hsr
    have h₀ := mul_nonneg hL.le (sub_nonneg.mpr hsr)
    have hg' := R.density_gain v j (hz z h) hδ (hy z h) (hw z h).norm (hw z h).perp
      (hn j) s r (sub_nonneg.mp (h₀.trans ha)) t ht
    rw [← mul_assoc,mul_comm (r-s)]
    exact (mul_le_mul_of_nonneg_left (hl (z,s) ⟨h,Metric.ball_subset_closedBall hs⟩ t ht)
      h₀).trans ((mul_le_mul_of_nonneg_right ha hg'.1).trans hg'.2)
  intro z h a
  have hh (l : Index) (hl : l.1 ≠ k) (r : ℝ) :
      changeBlock v k a l.1 l.2 = slot v j r l.1 l.2 := by
    rw [slot_other v j l r (fun e => hl (congrArg Prod.fst e))]
    simp only [changeBlock,Function.update_of_ne hl]
  have h₁ := R.side (hz z h) (hc z h (changeBlock v k a)) (hc z h (slot v j (a i)))
    (hw z h).norm (hw z h).perp (by
      rintro t ht ⟨m,l⟩
      by_cases hm : m = k
      · subst m
        by_cases he : l = i
        · subst l
          left
          simp [j,slot,changeBlock]
        · exact Or.inr ((hw z h).other l he t ht)
      · exact Or.inl (hh (m,l) hm _))
  have h₂ := R.side (hz z h) (hc z h (changeBlock v k a)) (hc z h (slot v j 0))
    (u := -C.u z) (by rw [norm_neg,(hw z h).norm])
    (by rw [inner_neg_left,(hw z h).perp,neg_zero]) (by
      rintro t ht ⟨m,l⟩
      by_cases hm : m = k
      · subst m
        exact Or.inr ((hw z h).dark l t ht)
      · exact Or.inl (hh (m,l) hm _))
  exact congrArg₂ (· - ·) h₁ h₂

lemma blocks {k : ℕ} {K : Set Endpoints} (hK : IsCompact K)
    (hz : ∀ z ∈ K, z.1 ≠ z.2) (hδ : δ ≤ 1/2) (hy : ∀ z ∈ K, ‖foot z‖ < R.ρ)
    (hb : ∀ i, Continuous (b i)) (hn : ∀ i x, 0 ≤ b i x)
    (C : ∀ i, Chart (fun j => b (k,j)) K i) (v : Controls) :
    Nonempty (Block R.body K k v) := by
  choose A hA using fun i => R.make_test hK hz hδ hy hb hn v i (C i)
  refine block_of_arcs hK k v (fun i => (C i).u)
    (fun i z h => unit_ne ((C i).win z h).norm) ?_ A hA
  intro i z h
  have ho := ((C i).win z h).perp
  rw [dir,unit,real_inner_smul_right] at ho
  exact (mul_eq_zero.mp ho).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz z h).symm)))

end Response
end Series

namespace Series

def Admissible (P : (E → ℝ) → Prop) (f : E → ℝ) :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ P f

def Usable (P : (E → ℝ) → Prop) (K : Set Endpoints) : Prop :=
  (∀ z ∈ K, z.1 ≠ z.2) ∧ ∃ B : Fin 7 → E → ℝ, (∀ i, Admissible P (B i)) ∧
    ∀ i, Nonempty (Chart B K i)

def available (P : (E → ℝ) → Prop) :=
  {z : Endpoints | ∃ U ∈ 𝓝 z, Usable P U}

def Chart.restrict {B : Fin 7 → E → ℝ} {i} {K U : Set Endpoints}
    (C : Chart B U i) (h : K ⊆ U) : Chart B K i :=
  ⟨C.u,fun z hz => C.smooth z (h hz),C.t,C.ht,fun z hz => C.win z (h hz)⟩

lemma Usable.mono {P K U} (hu : Usable P U) (h : K ⊆ U) : Usable P K := by
  obtain ⟨hd,B,hb,hc⟩ := hu
  exact ⟨fun z hz => hd z (h hz),B,hb,fun i => (hc i).map (fun C => C.restrict h)⟩

lemma select_charts {P : (E → ℝ) → Prop} (h₀ : P 0) :
    ∃ K : ℕ → Set Endpoints, (∀ k, IsCompact (K k) ∧ Usable P (K k)) ∧
      ∀ z ∈ available P, ∃ k, z ∈ K k := by
  by_cases h : (available P).Nonempty
  · obtain ⟨K,hK,hc⟩ := countable_patches h isClosed_univ (Usable P) (by
      rintro z ⟨U,hU,hu⟩
      exact ⟨U,hU,fun _ _ hk => hu.mono (hk.trans inter_subset_left)⟩) (subset_univ _)
    exact ⟨K,fun k => ⟨(hK k).1,(hK k).2.2⟩,hc⟩
  · refine ⟨fun _ => ∅,fun _ => ⟨isCompact_empty,fun _ h => h.elim,
      fun _ => 0,fun _ => ⟨contDiff_const,HasCompactSupport.zero,fun _ => le_rfl,h₀⟩,
      fun i => ⟨⟨fun _ => 0,fun _ h => h.elim,0,by constructor <;> norm_num,
        fun _ h => h.elim⟩⟩⟩,fun z hz => (h ⟨z,hz⟩).elim⟩

def paired (a : E) (S : Shell) :=
  (∀ z, (Submodule.span ℝ {a}).reflection z ∈ S.body ↔ z ∈ S.body) ∨
  (∀ u : E, u ≠ 0 → inner ℝ u (-a-a) = 0 →
    Matched (arc S.body a (-a) u) (arc S.body a (-a) (-u)))

/-- Geometric inputs on individual profiles and the resulting shells. -/
structure Atlas (n : ℕ) where
  a : Fin n → E
  sep : ∀ i j, a i = a j ∨ a i = -a j → i = j
  norm : ∀ i, ‖a i‖ = 1
  P : (E → ℝ) → Prop
  zero : P 0
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/2
  keep : ∀ (b : Index → E → ℝ) (_ : ∀ i, P (b i)) (R : Response b δ)
    (v : Controls) (i : Fin n), (R.sh v).H (a i) = 1 ∧ (R.sh v).H (-a i) = 1 ∧
      paired (a i) (R.sh v)
  cover : ∀ (b : Index → E → ℝ) (_ : ∀ i, P (b i)) (R : Response b δ)
    (v : Controls) (p q : E), IsSpecialChord (R.body v) p q →
      (∃ i, s(p,q) = s(a i,-a i)) ∨ (p,q) ∈ available P

end Series

namespace Series

/-- Restrict the selected tests to the compact sublevel where every
control can be used. This restriction is made after choosing the profiles. -/
theorem Atlas.design {n : ℕ} (A : Atlas n) : Nonempty (Design n) := by
  classical
  obtain ⟨K,hK,hcover⟩ := select_charts A.zero
  choose B hB hchart using fun k => (hK k).2.2
  let b : Index → E → ℝ := fun i => B i.1 i.2
  have hb (i : Index) : Admissible A.P (b i) := hB i.1 i.2
  obtain ⟨R⟩ := response b (fun i => (hb i).1) (fun i => (hb i).2.1) A.pos
  have hp (i : Index) : A.P (b i) := (hb i).2.2.2
  let L := fun k => K k ∩ (fun z => ‖foot z‖) ⁻¹' Iic (R.ρ/2)
  have hd (k) (z) (hz : z ∈ L k) : z.1 ≠ z.2 := (hK k).2.1 z hz.1
  have hy (k) (z) (hz : z ∈ L k) : ‖foot z‖ < R.ρ :=
    lt_of_le_of_lt (show ‖foot z‖ ≤ R.ρ/2 from hz.2) (half_lt_self R.rho_pos)
  have hk (k) : IsCompact (L k) := by
    have hc : ContinuousOn (fun z => ‖foot z‖) (K k) :=
      fun z hz => (smooth_foot ((hK k).2.1 z hz)).continuousAt.norm.continuousWithinAt
    exact (hK k).1.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (hK k).1.isClosed isClosed_Iic) inter_subset_left
  refine ⟨⟨R.body,fun v => (R.sh v).solid,A.a,A.sep,?_,fun v i => (A.keep b hp R v i).2.2,
    L,?_,hk,fun k => R.body_regular A.small _ (hd k) (hy k),?_⟩⟩
  · intro v i
    obtain ⟨h₁,h₂,_⟩ := A.keep b hp R v i
    refine ⟨(R.sh v).edge.mpr h₁,(R.sh v).edge.mpr h₂,?_⟩
    intro he
    have h := congrArg (inner ℝ (A.a i)) he
    rw [inner_neg_right,real_inner_self_eq_norm_sq,A.norm] at h
    norm_num at h
  · intro v p q h
    rcases A.cover b hp R v p q h with ha|ha
    · exact Or.inl ha
    obtain ⟨k,hk'⟩ := hcover _ ha
    exact Or.inr ⟨k,hk',(R.offset v p q h).le⟩
  · intro k v
    exact R.blocks (hk k) (hd k) A.small (hy k) (fun i => (hb i).1.continuous)
      (fun i => (hb i).2.2.1) (fun i => (hchart k i).some.restrict inter_subset_left) v

end Series


namespace Series

open Shell
open scoped ContDiff

lemma unit_mul {r : ℝ} (hr : 0 < r) (x : E) : unit (r • x) = unit x := by
  simp only [unit,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,mul_smul,
    inv_smul_smul₀ hr.ne']

/-- The transverse direction used to inspect the ray pointing towards w. -/
def transv (w d : E) := unit (w - inner ℝ w d • d)

lemma transv_perp (w : E) {d : E} (hd : ‖d‖ = 1) : inner ℝ (transv w d) d = 0 := by
  rw [transv,unit,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hd,one_pow,mul_one,sub_self,mul_zero]

lemma transv_reg {w d : E} (h : w - inner ℝ w d • d ≠ 0) :
    ContDiffAt ℝ 2 (transv w) d := by
  have hc : ContDiff ℝ 2 (fun x : E => w - inner ℝ w x • x) :=
    contDiff_const.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)
  exact (smooth_unit h).comp (f := fun x : E => w - inner ℝ w x • x) d hc.contDiffAt

lemma through_near {d : E} {u : E → E} (hd : ‖d‖ = 1) (hu : ‖u d‖ = 1)
    (ho : inner ℝ (u d) d = 0) (hc : ContinuousAt u d)
    (B : E → ℝ) (P : ℝ → Prop) (K : Set ℝ) (hk : IsCompact K) (hK : K ⊆ Icc (-1 : ℝ) 1)
    (h : ∀ t ∈ K, ∀ᶠ x in 𝓝 (unit (ray d (u d) t)), P (B x)) :
    ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ∀ t ∈ K, Through B p.1 p.2 (u p.2) t P := by
  let A (p : (E × E) × ℝ) (a : ℝ) :=
    a • p.1.1 + ray p.1.2 (u p.1.2) p.2
  have ha : ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ∀ t ∈ K,
      ∀ a ∈ Icc (0 : ℝ) 16, P (B (unit (A (p,t) a))) := by
    apply hk.eventually_forall_of_forall_eventually
    intro t ht
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a _
    let z : ((E × E) × ℝ) × ℝ := (((0,d),t),a)
    have hv : ContinuousAt (fun q : ((E × E) × ℝ) × ℝ => u q.1.1.2) z :=
      hc.comp (f := fun q : ((E × E) × ℝ) × ℝ => q.1.1.2)
        continuous_fst.fst.snd.continuousAt
    have hA : ContinuousAt (Function.uncurry A) z := by
      change ContinuousAt (fun q : ((E × E) × ℝ) × ℝ =>
        q.2 • q.1.1.1 + (q.1.2 • q.1.1.2 + (1-q.1.2^2) • u q.1.1.2)) z
      fun_prop
    have he : Function.uncurry A z = ray d (u d) t := by simp [z,Function.uncurry,A]
    have hn : Function.uncurry A z ≠ 0 := by
      rw [he]
      exact ray_ne (unit_ne hd) (unit_ne hu) ho t
    have hh := h t ht
    rw [← he] at hh
    exact ((smooth_unit hn).continuousAt.comp (f := Function.uncurry A) hA).eventually hh
  have hb : ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ∀ t ∈ K, ‖ray p.2 (u p.2) t‖ < 4 := by
    apply hk.eventually_forall_of_forall_eventually
    intro t ht
    have hv : ContinuousAt (fun q : (E × E) × ℝ => u q.1.2) ((0,d),t) :=
      hc.comp (f := fun q : (E × E) × ℝ => q.1.2) continuous_fst.snd.continuousAt
    have hr : ContinuousAt (fun q : (E × E) × ℝ => ‖ray q.1.2 (u q.1.2) q.2‖)
        ((0,d),t) := by unfold ray; fun_prop
    exact hr.eventually (eventually_lt_nhds ((ray_norm hd hu (hK ht)).trans_lt (by norm_num)))
  have hy' : ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ‖p.1‖ < 1/4 :=
    continuous_fst.norm.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [ha,hb,hy'] with p hp hp' hy
  intro t ht r hr hnorm
  have hbound := hnorm.trans (norm_add_le _ _)
  rw [norm_smul,Real.norm_of_nonneg hr.le] at hbound
  have hle : r⁻¹ ≤ 16 := by
    rw [inv_le_iff_one_le_mul₀ hr]
    nlinarith [mul_lt_mul_of_pos_left (hp' t ht) hr]
  have hw := hp t ht r⁻¹ ⟨(inv_pos.mpr hr).le,hle⟩
  rw [← unit_mul (inv_pos.mpr hr) (p.1 + r • _),smul_add,inv_smul_smul₀ hr.ne']
  exact hw

end Series

namespace Series

open Shell
open scoped ContDiff

def Visible (P : (E → ℝ) → Prop) (d : E) : Prop :=
  ∃ B : Fin 7 → E → ℝ, (∀ i, Admissible P (B i)) ∧
    ∀ i, ∃ u : E → E, ContDiffAt ℝ 2 u d ∧ ∃ t ∈ Icc (-1 : ℝ) 1,
      ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ‖p.2‖ = 1 → Window B i t p.1 p.2 (u p.2)

lemma Visible.near {P : (E → ℝ) → Prop} {d : E} (h : Visible P d) :
    ∀ᶠ p : E × E in 𝓝 ((0 : E),d), ∀ z : Endpoints, z.1 ≠ z.2 →
      (foot z,dir z) = p → z ∈ available P := by
  obtain ⟨B,hB,h⟩ := h
  choose u hu t ht hw using h
  let S (p : E × E) := ∀ i, ContDiffAt ℝ 2 (u i) p.2 ∧
    (‖p.2‖ = 1 → Window B i (t i) p.1 p.2 (u i p.2))
  have hs : ∀ᶠ p in 𝓝 ((0 : E),d), S p := by
    unfold S
    apply eventually_all.mpr
    intro i
    exact (continuous_snd.continuousAt.eventually
      ((hu i).eventually (by norm_num))).and (hw i)
  filter_upwards [eventually_eventually_nhds.mpr hs] with p hp
  rintro z hz rfl
  have hc : ContinuousAt (fun y => (foot y,dir y)) z :=
    (smooth_foot hz).continuousAt.prodMk (smooth_dir hz).continuousAt
  have hn : ∀ᶠ y : Endpoints in 𝓝 z, y.1 ≠ y.2 :=
    (show ContinuousAt (fun y : Endpoints => y.1-y.2) z from
      (continuous_fst.sub continuous_snd).continuousAt).eventually_ne (sub_ne_zero.mpr hz) |>.mono
        (fun _ hh => sub_ne_zero.mp hh)
  let U := {y : Endpoints | y.1 ≠ y.2 ∧ S (foot y,dir y)}
  refine ⟨U,hn.and (hc.eventually hp),fun y hy => hy.1,B,hB,fun i => ?_⟩
  refine ⟨⟨u i ∘ dir,fun y hy => ((hy.2 i).1).comp y (smooth_dir hy.1),t i,ht i,?_⟩⟩
  exact fun y hy => (hy.2 i).2 (norm_direction (sub_ne_zero.mpr hy.1.symm))

end Series

namespace Series
open Shell

def Avoid (f : E → ℝ) (d u : E) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ x in 𝓝 (unit (ray d u t)), f x = 0

lemma transv_hit {d w : E} (h : w - inner ℝ w d • d ≠ 0) :
    ∃ t ∈ Icc (-1 : ℝ) 1, unit (ray d (transv w d) t) = unit w := by
  let v := w - inner ℝ w d • d
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr h
  obtain ⟨t,ht,he⟩ := ray_parameter (inner ℝ w d / ‖v‖)
  have hp : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  have hr : ray d (transv w d) t = ((1-t^2) * ‖v‖⁻¹) • w := by
    change t • d + (1-t^2) • (‖v‖⁻¹ • (w - inner ℝ w d • d)) = _
    rw [div_eq_mul_inv] at he
    conv_lhs => lhs; rw [he]
    module
  rw [hr,unit_mul (by positivity)]

lemma light {P : (E → ℝ) → Prop} {d : E} (hd : ‖d‖ = 1)
    (w : Fin 7 → E) (hw : ∀ i, w i - inner ℝ (w i) d • d ≠ 0)
    (B : Fin 7 → E → ℝ) (hb : ∀ i, Admissible P (B i))
    (hp : ∀ i, 0 < B i (unit (w i)))
    (hm : ∀ i j, Avoid (B j) d (-transv (w i) d))
    (hx : ∀ i j, j ≠ i → Avoid (B j) d (transv (w i) d)) :
    Visible P d := by
  refine ⟨B,hb,fun i => ?_⟩
  let u := transv (w i)
  have hu : ‖u d‖ = 1 := norm_direction (hw i)
  have ho : inner ℝ (u d) d = 0 := transv_perp _ hd
  have hc := (transv_reg (hw i)).continuousAt
  obtain ⟨t,ht,ht'⟩ := transv_hit (hw i)
  refine ⟨u,transv_reg (hw i),t,ht,?_⟩
  have ha := through_near hd hu ho hc (B i) (0 < ·) {t} isCompact_singleton
    (singleton_subset_iff.mpr ht) (by
      rintro s rfl
      rw [ht']
      exact (hb i).1.continuous.continuousAt.eventually (eventually_gt_nhds (hp i)))
  have hm' := eventually_all.mpr fun j =>
    through_near hd (u := fun e => -u e) (by rw [norm_neg,hu])
      (by rw [inner_neg_left,ho,neg_zero]) hc.neg (B j) (· = 0)
      _ isCompact_Icc (Subset.refl _) (hm i j)
  have hx' := eventually_all.mpr fun j : {j // j ≠ i} =>
    through_near hd hu ho hc (B j.val) (· = 0) _ isCompact_Icc (Subset.refl _) (hx i _ j.property)
  have hn : ∀ᶠ p : E × E in 𝓝 ((0 : E),d), u p.2 ≠ 0 :=
    (hc.comp (f := Prod.snd) (x := ((0 : E),d)) continuous_snd.continuousAt).eventually_ne
      (unit_ne hu)
  filter_upwards [ha,hm',hx',hn] with p ha' hm'' hx'' hn' hd'
  refine ⟨?_,transv_perp _ hd',ha' t rfl,hm'',fun j hj => hx'' ⟨j,hj⟩⟩
  apply norm_direction
  intro he
  apply hn'
  simp only [u,transv,unit,he,smul_zero]

end Series

namespace Series

open Shell
open scoped ContDiff

def Clean (P : (E → ℝ) → Prop) (r : ℝ) (d l : E) : Prop :=
  ∃ u : E, inner ℝ u d = 0 ∧ inner ℝ u l ≠ 0 ∧
    ∀ f, P f → ∀ c ∈ Icc (0 : ℝ) 2, ∀ a b : ℝ,
      ‖(c*r) • l + a • d + b • u‖ = 1 → f ((c*r) • l + a • d + b • u) = 0

def Detect (P : (E → ℝ) → Prop) (r : ℝ) (d l : E) :=
  Clean P r d l ∨ ∀ z : Endpoints, z.1 ≠ z.2 → (foot z,dir z) = (r • l,d) → z ∈ available P

lemma uniform_detect {P : (E → ℝ) → Prop}
    (h : ∀ d l : E, ‖d‖ = 1 → ‖l‖ = 1 → inner ℝ l d = 0 → Visible P d ∨
      ∀ᶠ x : ℝ × E × E in 𝓝 ((0 : ℝ),d,l), Clean P x.1 x.2.1 x.2.2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ r : ℝ, 0 ≤ r → r < δ →
      ∀ q ∈ orthFrames, Detect P r q.1 q.2 := by
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ orthFrames, Detect P r q.1 q.2 := by
    apply orthFrames_compact.eventually_forall_of_forall_eventually
    rintro ⟨d,l⟩ ⟨hd,hl,ho⟩
    rcases h d l hd hl ho with hv|hc
    · let F : ℝ × E × E → E × E := fun x => (x.1 • x.2.2,x.2.1)
      have hf : Continuous F := by unfold F; fun_prop
      have he : Tendsto F (𝓝 (0,d,l)) (𝓝 (0,d)) := by
        simpa only [F,zero_smul] using hf.tendsto (0,d,l)
      exact (he.eventually hv.near).mono fun _ ha => Or.inr ha
    · exact hc.mono fun _ ha => Or.inl ha
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min ε (1/2),lt_min hε (by norm_num),min_le_right _ _,fun r hr hr' => he ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hr]
  exact hr'.trans_le (min_le_left _ _)

lemma centered_pair {S : Shell} {a : E} (ha : S.H a = 1) (hb : S.H (-a) = 1)
    {p q : E} (hs : IsSpecialChord S.body p q) (hf : foot (p,q) = 0)
    (hd : dir (p,q) = a ∨ dir (p,q) = -a) : s(p,q) = s(a,-a) := by
  have hh {x : E} (hx : S.H x = 1) (h : ∃ c : ℝ, x = c • dir (p,q)) : x = a ∨ x = -a := by
    obtain ⟨c,hc⟩ : ∃ c : ℝ, x = c • a := by
      obtain ⟨c,hc⟩ := h
      rcases hd with he|he
      · exact ⟨c,by rw [hc,he]⟩
      · exact ⟨-c,by rw [hc,he,smul_neg,neg_smul]⟩
    rcases le_total 0 c with h|h
    · rw [hc,S.homog _ h,ha,mul_one] at hx
      exact Or.inl (by rw [hc,show c = 1 by nlinarith,one_smul])
    · have hc' : x = (-c) • (-a) := by rw [neg_smul,smul_neg,neg_neg,hc]
      rw [hc',S.homog _ (neg_nonneg.mpr h),hb,mul_one] at hx
      exact Or.inr (by rw [hc',show -c = 1 by nlinarith,one_smul])
  let α := inner ℝ p (q-p) / inner ℝ (q-p) (q-p)
  have hp : p = α • (q-p) := sub_eq_zero.mp hf
  have he : ‖q-p‖ • dir (p,q) = q-p :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.2.2.1.symm)) _
  have hp' : p = (α*‖q-p‖) • dir (p,q) := by rw [mul_smul,he]; exact hp
  have hq' : q = (α*‖q-p‖ + ‖q-p‖) • dir (p,q) := by rw [add_smul,← hp',he]; module
  rcases hh (S.edge.mp hs.1) ⟨_,hp'⟩ with h₁|h₁ <;>
    rcases hh (S.edge.mp hs.2.1) ⟨_,hq'⟩ with h₂|h₂
  · exact (hs.2.2.1 (h₁.trans h₂.symm)).elim
  · exact Sym2.eq_iff.mpr (.inl ⟨h₁,h₂⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨h₁,h₂⟩)
  · exact (hs.2.2.1 (h₁.trans h₂.symm)).elim

namespace Response
variable {b : Index → E → ℝ} {δ : ℝ} (R : Response b δ)

lemma clean_false {P : (E → ℝ) → Prop} (hb : ∀ i, P (b i)) (hδ : δ ≤ 1/2)
    {v : Controls} {p q : E} (hs : IsSpecialChord (R.body v) p q)
    {r : ℝ} (hr : 0 < r) {l : E} (hy : foot (p,q) = r • l)
    (he : Clean P r (dir (p,q)) l) : False := by
  obtain ⟨u,ho,hu,h⟩ := he
  let α := inner ℝ p (q-p) / inner ℝ (q-p) (q-p)
  have hn : q-p ≠ 0 := sub_ne_zero.mpr hs.2.2.1.symm
  have hd : ‖q-p‖ • dir (p,q) = q-p := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
  have hp : p = r • l + α • (q-p) := by
    rw [← hy]
    exact (sub_add_cancel p (α • (q-p))).symm
  have ho' : inner ℝ u (q-p) = 0 := by rw [← hd,real_inner_smul_right,ho,mul_zero]
  have h₁ : (R.sh v).H (p + (-α) • (q-p)) < 1 := by
    rw [neg_smul,← sub_eq_add_neg]
    exact R.small hδ ((R.offset v p q hs).trans (half_lt_self R.rho_pos)) v
  have h₂ : inner ℝ u p = 0 := by
    apply (R.sh v).round_perp hs h₁ (fun x hx => (R.edge_smooth v x hx).of_le (by norm_num))
      (fun e => hu (by rw [e,inner_zero_left])) ho'
    rintro x ⟨s,t,hx⟩
    by_cases hx' : ‖x‖ < 1/2
    · exact iff_of_false (fun hh => hx'.not_ge (R.big hh)) (by
        intro hne
        nlinarith [norm_nonneg x])
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) (le_of_not_gt hx')
    have hunit : ‖unit x‖ = 1 := norm_direction (norm_pos_iff.mp hpos)
    have hround : (R.sh v).H (unit x) = 1 := by
      apply R.round v _ hunit
      intro i
      have hinv : ‖x‖⁻¹ ∈ Icc (0 : ℝ) 2 := ⟨(inv_pos.mpr hpos).le,by
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith⟩
      have eq : unit x = (‖x‖⁻¹*r) • l + (‖x‖⁻¹*(α+s)*‖q-p‖) • dir (p,q) +
          (‖x‖⁻¹*t) • u := by
        rw [mul_smul _ ‖q-p‖,hd]
        unfold unit
        conv_lhs => arg 2; rw [hx]
        have hline : p + s • (q-p) + t • u = r • l + (α+s) • (q-p) + t • u := by
          rw [add_smul,← add_assoc,← hp]
        rw [hline]
        module
      rw [eq] at hunit ⊢
      exact h _ (hb i) _ hinv _ _ hunit
    rw [R.expand _ x (norm_pos_iff.mp hpos),hround,mul_one]
  rw [hp,inner_add_right,real_inner_smul_right,real_inner_smul_right,ho',mul_zero,add_zero] at h₂
  exact (mul_ne_zero hr.ne' hu) h₂

end Response
end Series

namespace Series
open Shell

def Keeps (P : (E → ℝ) → Prop) (a : E) : Prop :=
  (∀ f, P f → f a = 0 ∧ f (-a) = 0) ∧
  ((∀ f, P f → ∀ x, f ((Submodule.span ℝ {a}).reflection x) = f x) ∨
   ((∀ f, P f → ∀ v : E, ‖v‖ = 1 → inner ℝ v a = 0 → f v = 0) ∧
    (∀ f, P f → ∀ v : E, ‖v‖ = 1 → inner ℝ v a = 0 →
      ∀ b ∈ ({a,-a} : Set E), ∀ s t : ℝ, 0 < s → 0 < t →
      f (s • b + t • v) = f (t • b + s • (-v)))))

lemma Response.transport {b : Index → E → ℝ} {δ : ℝ} (R : Response b δ)
    (v : Controls) {x y : E} (h : ‖x‖ = ‖y‖)
    (hb : ∀ i, b i (unit x) = b i (unit y)) : (R.sh v).H x = (R.sh v).H y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (h.symm.trans (by rw [hx,norm_zero]))
    rw [hx,hy]
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (by rw [← h]; exact norm_ne_zero_iff.mpr hx)
  have he : scalar R.w v b (unit x) = scalar R.w v b (unit y) := by
    funext i
    rw [scalar,scalar,hb]
  have hh := R.formula v _ (norm_direction hx)
  change HasSum (scalar R.w v b (unit x)) (1 - (R.sh v).H (unit x)) at hh
  rw [he] at hh
  have eq : (R.sh v).H (unit x) = (R.sh v).H (unit y) :=
    by
      have hh' : HasSum (scalar R.w v b (unit y)) (1 - (R.sh v).H (unit y)) :=
        R.formula v _ (norm_direction hy)
      linarith [hh.unique hh']
  rw [R.expand _ x hx,R.expand _ y hy,h,eq]

lemma Keeps.realize {P : (E → ℝ) → Prop} {a : E} (ha : ‖a‖ = 1) (h : Keeps P a)
    {b : Index → E → ℝ} (hb : ∀ i, P (b i)) {δ : ℝ} (R : Response b δ) (v : Controls) :
    (R.sh v).H a = 1 ∧ (R.sh v).H (-a) = 1 ∧ paired a (R.sh v) := by
  refine ⟨R.round v _ ha (fun i => (h.1 _ (hb i)).1),
    R.round v _ (by rw [norm_neg,ha]) (fun i => (h.1 _ (hb i)).2),?_⟩
  rcases h.2 with h'|⟨he,h'⟩
  · left
    intro x
    let T := (Submodule.span ℝ {a}).reflection
    have hh : (R.sh v).H (T x) = (R.sh v).H x := by
      apply R.transport v (T.norm_map x)
      intro i
      rw [unit,T.norm_map,← map_smul]
      exact h' _ (hb i) _
    exact iff_of_eq (congrArg (· ≤ 1) hh)
  · right
    apply (R.sh v).meridian_keep ha (fun w hw ho => R.round v _ hw (fun i => he _ (hb i) w hw ho))
    intro w hw ho c hc s t hs ht
    have hc' : ‖c‖ = 1 ∧ inner ℝ w c = 0 := by
      rcases hc with rfl|hc
      · exact ⟨ha,ho⟩
      · rw [Set.mem_singleton_iff] at hc
        rw [hc,norm_neg,inner_neg_right,ho,neg_zero]
        exact ⟨ha,rfl⟩
    have hn : ∀ x y : ℝ, ‖x • c + y • w‖^2 = x^2 + y^2 := by
      intro x y
      rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right]
      simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm w c,hc'.2]
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hc'.1,hw]
      ring
    have heq : ‖s • c + t • w‖ = ‖t • c + s • (-w)‖ := by
      rw [smul_neg,← neg_smul]
      nlinarith [hn s t,hn t (-s),norm_nonneg (s • c + t • w),norm_nonneg (t • c + (-s) • w)]
    refine iff_of_eq (congrArg (· = 1) (R.transport v heq ?_))
    intro i
    have hp : 0 < ‖s • c + t • w‖ := by
      nlinarith [hn s t,norm_nonneg (s • c + t • w)]
    rw [unit,unit,← heq,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    exact h' _ (hb i) w hw ho c hc _ _ (by positivity) (by positivity)

structure Geometry (n : ℕ) where
  a : Fin n → E
  sep : ∀ i j, a i = a j ∨ a i = -a j → i = j
  norm : ∀ i, ‖a i‖ = 1
  P : (E → ℝ) → Prop
  zero : P 0
  keep : ∀ i, Keeps P (a i)
  tests : ∀ d, ‖d‖ = 1 → (∃ i, d = a i ∨ d = -a i) ∨ Visible P d
  clean : ∀ i d, d = a i ∨ d = -a i → ∀ l : E, ‖l‖ = 1 → inner ℝ l d = 0 →
    ∀ᶠ x : ℝ × E × E in 𝓝 ((0 : ℝ),d,l), Clean P x.1 x.2.1 x.2.2

theorem Geometry.atlas {n : ℕ} (G : Geometry n) : Nonempty (Atlas n) := by
  obtain ⟨δ,hδ,hsmall,hd⟩ := uniform_detect (P := G.P) (by
    intro d l hd hl ho
    rcases G.tests d hd with ⟨i,hi⟩|hv
    · exact Or.inr (G.clean i d hi l hl ho)
    · exact Or.inl hv)
  refine ⟨⟨G.a,G.sep,G.norm,G.P,G.zero,δ,hδ,hsmall,
    fun _ hb R v i => (G.keep i).realize (G.norm i) hb R v,?_⟩⟩
  intro b hb R v p q hs
  let d := dir (p,q)
  let y := foot (p,q)
  have hn : ‖d‖ = 1 := norm_direction (sub_ne_zero.mpr hs.2.2.1.symm)
  by_cases hy : y = 0
  · rcases G.tests d hn with ⟨i,hi⟩|hv
    · obtain ⟨ha,ha',_⟩ := (G.keep i).realize (G.norm i) hb R v
      exact Or.inl ⟨i,centered_pair ha ha' hs hy hi⟩
    · exact Or.inr (hv.near.self_of_nhds (p,q) hs.2.2.1 (Prod.ext hy rfl))
  have ho : inner ℝ (unit y) d = 0 := by
    have h : inner ℝ y (q-p) = 0 := proj_perp _ _
    change inner ℝ (‖y‖⁻¹ • y) (‖q-p‖⁻¹ • (q-p)) = 0
    rw [real_inner_smul_left,real_inner_smul_right,h,mul_zero,mul_zero]
  have hr : ‖y‖ < δ := (R.offset v p q hs).trans_le
    ((half_lt_self R.rho_pos).le.trans R.rho_le)
  have he : foot (p,q) = ‖y‖ • unit y := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y).symm
  rcases hd ‖y‖ (norm_nonneg _) hr (d,unit y) ⟨hn,norm_direction hy,ho⟩ with hc|hv
  · exact (R.clean_false hb hsmall hs (norm_pos_iff.mpr hy) he hc).elim
  · exact Or.inr (hv (p,q) hs.2.2.1 (Prod.ext he rfl))

end Series

namespace Series
open Shell Rays

def vec (v : Coord) : E := !₂[v.1,v.2.1,v.2.2]
def xyz (x : E) : Coord := (x 0,x 1,x 2)

lemma vec_xyz (x : E) : vec (xyz x) = x := by
  ext i
  fin_cases i <;> rfl

lemma xyz_vec (x : Coord) : xyz (vec x) = x := rfl

lemma vec_ne {v : Coord} (h : v ≠ 0) : vec v ≠ 0 := by
  intro e
  apply h
  rw [← xyz_vec v,e]
  rfl

lemma xyz_ne {v : E} (h : v ≠ 0) : xyz v ≠ 0 := by
  intro e
  apply h
  rw [← vec_xyz v,e]
  ext i
  fin_cases i <;> rfl

def vol (d w x : E) := det (xyz d) (xyz w) (xyz x)

lemma vol_cont : Continuous (fun p : E × E × E => vol p.1 p.2.1 p.2.2) := by
  unfold vol xyz det triple
  fun_prop

lemma vol_plane (d w : E) (a b : ℝ) : vol d w (a • d + b • w) = 0 := by
  simp only [vol,det,xyz,triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma vol_smul (d w x : E) (r : ℝ) : vol d w (r • x) = r * vol d w x := by
  simp only [vol,det,xyz,triple,PiLp.smul_apply,smul_eq_mul]
  ring

lemma vol_parallel {w d : E} (h : w - inner ℝ w d • d = 0) (x : E) : vol d w x = 0 := by
  conv_lhs => arg 2; rw [sub_eq_zero.mp h]
  simp only [vol,det,xyz,triple,PiLp.smul_apply,smul_eq_mul]
  ring

def trail (d u : E) : Set E := (fun t => unit (ray d u t)) '' Icc (-1 : ℝ) 1

lemma closed_trail {d u : E} (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ u d = 0) :
    IsClosed (trail d u) := by
  have hc : Continuous (ray d u) := by unfold ray; fun_prop
  exact (isCompact_Icc.image_of_continuousOn (f := fun t => unit (ray d u t))
    (fun t _ => ((smooth_unit (ray_ne (unit_ne hd) (unit_ne hu) ho t)).continuousAt.comp
      (f := ray d u) hc.continuousAt).continuousWithinAt)).isClosed

lemma vol_trail {d w x : E} (hx : x ∈ trail d (transv w d) ∨ x ∈ trail d (-transv w d)) :
    vol d w x = 0 := by
  have he (s b : ℝ) : vol d w (unit (s • d + b • transv w d)) = 0 := by
    let r := ‖w - inner ℝ w d • d‖⁻¹
    rw [unit,vol_smul]
    have hh : s • d + b • transv w d =
        (s-b*r*inner ℝ w d) • d + (b*r) • w := by
      change s • d + b • (r • (w - inner ℝ w d • d)) = _
      module
    rw [hh,vol_plane,mul_zero]
  rcases hx with ⟨t,_,rfl⟩|⟨t,_,rfl⟩
  · exact he t (1-t^2)
  · change vol d w (unit (ray d (-transv w d) t)) = 0
    rw [ray,smul_neg,← neg_smul]
    exact he t _

lemma own_trail {d w : E} (hd : ‖d‖ = 1) (hw : w - inner ℝ w d • d ≠ 0) :
    unit w ∉ trail d (-transv w d) := by
  have hu : ‖transv w d‖ = 1 := norm_direction hw
  have ho := transv_perp w hd
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hp : 0 < inner ℝ (transv w d) w := by
    have he : inner ℝ (transv w d) (w - inner ℝ w d • d) = inner ℝ (transv w d) w := by
      rw [inner_sub_right,real_inner_smul_right,ho,mul_zero,sub_zero]
    rw [← he,transv,unit,real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) (real_inner_self_pos.mpr hw)
  have hp' : 0 < inner ℝ (transv w d) (unit w) := by
    rw [unit,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hp
  rintro ⟨t,ht,h⟩
  change unit (ray d (-transv w d) t) = unit w at h
  rw [← h,unit,real_inner_smul_right] at hp'
  apply hp'.not_ge
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,
    mul_zero,zero_add,inner_neg_right,real_inner_self_eq_norm_sq,hu]
  nlinarith [ht.1,ht.2]

/-- Every open set around the finite orbit can carry a profile that is
positive at its distinguished point. -/
def Rich (P : (E → ℝ) → Prop) {I : Type} (f : I → Angles → Coord) (U : Set Angles) :=
  ∀ w ∈ U, ∀ V : Set E, IsOpen V → (∀ i, unit (vec (f i w)) ∈ V) →
    ∃ b, Admissible P b ∧ 0 < b (unit (vec (base w))) ∧ tsupport b ⊆ V

lemma orbit_visible {P : (E → ℝ) → Prop} {I : Type} [Finite I] (e : I)
    (f : I → Angles → Coord) (he : f e = base)
    (hs : ∀ i, spans (f i)) (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    (U : Set Angles) (hU : IsOpen U) (hn : U.Nonempty) (hr : Rich P f U)
    {d : E} (hd : ‖d‖ = 1)
    (ht : ∀ i, i ≠ e → ∃ w, det (xyz d) (base w) (f i w) ≠ 0) : Visible P d := by
  classical
  obtain ⟨w,hw,hh⟩ := seven e f hs ha (xyz d) (xyz_ne (unit_ne hd)) ht U hU hn
  let v := fun i => vec (base (w i))
  let u := fun i => transv (v i) d
  have hv (i j k) (h : i ≠ j ∨ k ≠ e) : vol d (v i) (unit (vec (f k (w j)))) ≠ 0 := by
    have hn : vol d (v i) (vec (f k (w j))) ≠ 0 := hh i j k h
    have hx : vec (f k (w j)) ≠ 0 := by
      intro h'
      rw [h'] at hn
      exact hn (by simpa only [zero_smul,add_zero] using vol_plane d (v i) 0 0)
    rw [unit,vol_smul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hn
  have hx (i) : v i - inner ℝ (v i) d • d ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact fun h => hv i j e (Or.inl hj.symm) (vol_parallel h _)
  have hu (i) : ‖u i‖ = 1 := norm_direction (hx i)
  have ho (i) : inner ℝ (u i) d = 0 := transv_perp _ hd
  let V := fun j => ⋂ i, (trail d (-u i))ᶜ ∩ (if i = j then univ else (trail d (u i))ᶜ)
  have hv' (j) : IsOpen (V j) := by
    apply isOpen_iInter_of_finite
    intro i
    refine (closed_trail hd (u := -u i) (by rw [norm_neg,hu]) (by rw [inner_neg_left,ho,neg_zero])).isOpen_compl.inter ?_
    split
    · exact isOpen_univ
    · exact (closed_trail hd (hu i) (ho i)).isOpen_compl
  have hm (j k) : unit (vec (f k (w j))) ∈ V j := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : i = j
    · subst i
      rw [if_pos rfl]
      refine ⟨?_,mem_univ _⟩
      by_cases hk : k = e
      · rw [hk,he]
        exact own_trail hd (hx j)
      exact fun h => hv j j k (Or.inr hk) (vol_trail (Or.inr h))
    · rw [if_neg hi]
      exact ⟨fun h => hv i j k (Or.inl hi) (vol_trail (Or.inr h)),
        fun h => hv i j k (Or.inl hi) (vol_trail (Or.inl h))⟩
  choose B hB hp hs' using fun j => hr (w j) (hw j) (V j) (hv' j) (hm j)
  apply light hd v hx B hB hp
  · intro i j t ht'
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact fun h => (mem_iInter.mp (hs' j h) i).1 ⟨t,ht',rfl⟩
  · intro i j hj t ht'
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    have h' := (mem_iInter.mp (hs' j h) i).2
    rw [if_neg hj.symm] at h'
    exact h' ⟨t,ht',rfl⟩

end Series

namespace Series
open Rays

lemma base_analytic : AnalyticOnNhd ℝ base univ := by
  intro w _
  exact (Real.analyticAt_cos.comp analyticAt_fst).prod
    ((Real.analyticAt_sin.comp analyticAt_fst).prod analyticAt_snd)

lemma free_visible (d : E) (hd : ‖d‖ = 1) : Visible (fun _ => True) d := by
  refine orbit_visible () (fun _ => base) rfl (fun _ => base_spans)
    (fun _ => base_analytic) univ isOpen_univ univ_nonempty ?_ hd ?_
  swap
  · intro i hi
    exact (hi (Subsingleton.elim _ _)).elim
  intro w _ V hv h
  let x := unit (vec (base w))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h ()))
  let b : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨b,⟨b.contDiff,b.hasCompactSupport,b.nonneg',trivial⟩,?_,?_⟩
  · exact zero_lt_one.trans_eq (b.one_of_mem_closedBall
      (Metric.mem_closedBall_self b.rIn_pos.le)).symm
  · rw [b.tsupport_eq]
    exact hs

/-- With no prescribed symmetries, use a single bump at each chosen
direction and no copies. Every direction is then testable. -/
theorem zero_geometry : Nonempty (Geometry 0) := by
  exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => True,trivial,
    fun i => Fin.elim0 i,fun d hd => Or.inr (free_visible d hd),fun i => Fin.elim0 i⟩⟩

theorem Geometry.realize {n : ℕ} (G : Geometry n) :
    ∃ C : Set E, IsConvexSolid C ∧ (specialChords C).encard = n :=
  G.atlas.elim fun A => A.design.elim fun D => D.realize

theorem no_special_chord :
    ∃ C : Set E, IsConvexSolid C ∧ (specialChords C).encard = (0 : ℕ) :=
  zero_geometry.elim fun G => G.realize

end Series

namespace Series
open Shell Rays

def Limited {I : Type} (c : I → E) (ε : ℝ) (P : (E → ℝ) → Prop) (b : E → ℝ) :=
  P b ∧ ∀ x, b x ≠ 0 → ∃ i, dist x (c i) < ε

lemma vol_shift (d w l : E) (r a b : ℝ) :
    vol d w (r • l + a • d + b • proj (0,d) w - r • l) = 0 := by
  let α := inner ℝ w d / inner ℝ d d
  have hp : proj (0,d) w = w - α • d := by simp only [proj,sub_zero,α]
  rw [hp,show r • l + a • d + b • (w - α • d) - r • l = (a-b*α) • d + b • w by module]
  exact vol_plane d w _ _

lemma clean_at {I : Type} [Finite I] (c : I → E) (P : (E → ℝ) → Prop)
    {d l w : E} (hd : ‖d‖ = 1) (ho : inner ℝ l d = 0)
    (hw : inner ℝ w l ≠ 0) (hv : ∀ i, vol d w (c i) ≠ 0) :
    ∀ᶠ z : ℝ × E in 𝓝 ((0 : ℝ),l),
      ∀ᶠ x : ℝ × E × E in 𝓝 ((0 : ℝ),d,z.2), Clean (Limited c z.1 P) x.1 x.2.1 x.2.2 := by
  let y : ℝ × E × E := (0,d,l)
  have hn := (real_inner_self_pos.mpr (unit_ne hd)).ne'
  have hproj : ContinuousAt (fun q : ℝ × E × E => proj (0,q.2.1) w) y := by
    simp only [proj,sub_zero]
    have hw' : ContinuousAt (fun q : ℝ × E × E => inner ℝ w q.2.1) y :=
      (continuous_const.inner continuous_snd.fst).continuousAt
    have hd' : ContinuousAt (fun q : ℝ × E × E => inner ℝ q.2.1 q.2.1) y :=
      (continuous_snd.fst.inner continuous_snd.fst).continuousAt
    exact continuousAt_const.sub ((hw'.div hd' hn).smul continuous_snd.fst.continuousAt)
  have hne : inner ℝ (proj (0,d) w) l ≠ 0 := by
    simp only [proj,sub_zero,inner_sub_left,real_inner_smul_left,real_inner_comm l d,
      ho,mul_zero,sub_zero]
    exact hw
  have hc : ∀ᶠ p : (ℝ × E × E) × E in 𝓝 (y,(0 : E)), ∀ i, ∀ t ∈ Icc (0 : ℝ) 2,
      vol p.1.2.1 w (p.2 + c i - (t*p.1.1) • p.1.2.2) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    let g : ((ℝ × E × E) × E) × ℝ → E × E × E :=
      fun z => (z.1.1.2.1,w,z.1.2 + c i - (z.2*z.1.1.1) • z.1.1.2.2)
    have hg : Continuous g := by unfold g; fun_prop
    apply (vol_cont.comp hg).continuousAt.eventually_ne
    simpa only [g,y,Function.comp_apply,zero_add,mul_zero,zero_smul,sub_zero] using hv i
  rw [nhds_prod_eq] at hc
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hc
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hB
  have hA' : ∀ᶠ q : ℝ × E × E in 𝓝 y, q ∈ A ∧ inner ℝ (proj (0,q.2.1) w) q.2.2 ≠ 0 :=
    Eventually.and hA ((hproj.inner continuous_snd.snd.continuousAt).eventually_ne hne)
  have hg : Tendsto (fun z : ℝ × E => ((0 : ℝ),d,z.2)) (𝓝 ((0 : ℝ),l)) (𝓝 y) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
  filter_upwards [hg.eventually hA'.eventually_nhds,
    (continuous_fst.continuousAt.eventually (eventually_lt_nhds hε))] with z hz hz'
  filter_upwards [hz] with q hq
  refine ⟨proj (0,q.2.1) w,by simpa only [sub_zero] using proj_perp (0,q.2.1) w,
    hq.2,?_⟩
  intro f hf t ht a b _
  by_contra h
  obtain ⟨i,hi⟩ := hf.2 _ h
  let x := (t*q.1) • q.2.2 + a • q.2.1 + b • proj (0,q.2.1) w
  have hh : x - c i ∈ B := he (by
    rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm_sub]
    exact lt_trans hi hz')
  have hvol := hAB (show (q,x-c i) ∈ A ×ˢ B from ⟨hq.1,hh⟩) i t ht
  simp only [sub_add_cancel] at hvol
  exact hvol (vol_shift _ _ _ _ _ _)

lemma clean_tube {I : Type} [Finite I] (c : I → E) (P : (E → ℝ) → Prop)
    {d w : E} (hd : ‖d‖ = 1) (hv : ∀ i, vol d w (c i) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ l : E, ‖l‖ = 1 → inner ℝ l d = 0 →
      ∀ᶠ x : ℝ × E × E in 𝓝 ((0 : ℝ),d,l), Clean (Limited c ε P) x.1 x.2.1 x.2.2 := by
  let K := Metric.sphere (0 : E) 1 ∩ {l | inner ℝ l d = 0}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ l ∈ K, ∀ᶠ x : ℝ × E × E in 𝓝 ((0 : ℝ),d,l),
      Clean (Limited c ε P) x.1 x.2.1 x.2.2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro l hl
    by_cases hn : inner ℝ w l = 0
    · have hn' : ‖l‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hl.1
      have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, vol d (w + t • l) (c i) ≠ 0 := by
        apply eventually_all.mpr
        intro i
        have hc : Continuous (fun t : ℝ => (d,w + t • l,c i)) := by fun_prop
        apply (vol_cont.comp hc).continuousAt.eventually_ne
        simpa only [Function.comp_apply,zero_smul,add_zero] using hv i
      obtain ⟨t,ht',h⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
      apply clean_at c P hd hl.2 _ ht'
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,hn',
        one_pow,mul_one,zero_add]
      exact (show 0 < t from h).ne'
    exact clean_at c P hd hl.2 hn hv
  filter_upwards [he] with ε hε
  exact fun l hl ho => hε l ⟨by rw [Metric.mem_sphere,dist_zero_right,hl],ho⟩

end Series

namespace Series

open Rays

/-- A single central support point and a single inspection direction
can be chosen generically for all the axes and all their copies. -/
lemma generic_center {J I : Type} [Finite J] [Finite I]
    (d : J → E) (hd : ∀ j, ‖d j‖ = 1) (f : I → Angles → Coord)
    (hs : ∀ i, spans (f i)) (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    {U : Set Angles} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ w ∈ U, ∃ v : E, ∀ j i, vol (d j) v (unit (vec (f i w))) ≠ 0 := by
  let A (k : J × I) (p : Angles × Angles) := det (xyz (d k.1)) (base p.1) (f k.2 p.2)
  have han (k) : AnalyticOnNhd ℝ (A k) univ := by
    intro p _
    have hb : AnalyticAt ℝ (fun q : Angles × Angles => base q.1) p :=
      (base_analytic _ (mem_univ _)).comp analyticAt_fst
    have hf : AnalyticAt ℝ (fun q : Angles × Angles => f k.2 q.2) p :=
      (ha k.2 _ (mem_univ _)).comp analyticAt_snd
    have ax := analyticAt_fst.comp hb
    have ay := analyticAt_fst.comp (analyticAt_snd.comp hb)
    have az := analyticAt_snd.comp (analyticAt_snd.comp hb)
    have bx := analyticAt_fst.comp hf
    have by' := analyticAt_fst.comp (analyticAt_snd.comp hf)
    have bz := analyticAt_snd.comp (analyticAt_snd.comp hf)
    have dx : AnalyticAt ℝ (fun _ => d k.1 0) p := analyticAt_const
    have dy : AnalyticAt ℝ (fun _ => d k.1 1) p := analyticAt_const
    have dz : AnalyticAt ℝ (fun _ => d k.1 2) p := analyticAt_const
    exact ((dz.mul ((ax.mul by').sub (ay.mul bx))).sub
      (az.mul ((dx.mul by').sub (dy.mul bx)))).add (bz.mul ((dx.mul ay).sub (dy.mul ax)))
  have hne (k : J × I) : ∃ p, A k p ≠ 0 := by
    obtain ⟨v,w,h⟩ := cross_exists (xyz_ne (unit_ne (hd k.1))) (hs k.2)
    exact ⟨(v,w),h⟩
  have hden : Dense (⋂ k, {p | A k p ≠ 0}) := by
    apply dense_iInter_of_isOpen _ (fun k => nonzero_dense (han k) (hne k))
    intro k
    exact (isClosed_eq (continuousOn_univ.mp (han k).continuousOn) continuous_const).isOpen_compl
  obtain ⟨⟨v,w⟩,hw,hh⟩ := dense_iff_inter_open.mp hden (univ ×ˢ U)
    (isOpen_univ.prod hU) (univ_nonempty.prod hn)
  refine ⟨w,hw.2,vec (base v),?_⟩
  intro j i
  have he : vol (d j) (vec (base v)) (vec (f i w)) ≠ 0 := mem_iInter.mp hh (j,i)
  have h' : vec (f i w) ≠ 0 := by
    intro hz
    rw [hz] at he
    exact he (by simpa only [zero_smul,add_zero] using vol_plane (d j) (vec (base v)) 0 0)
  rw [unit,vol_smul]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr h')) he

lemma vec_cont : Continuous vec := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun x : Coord => ![x.1,x.2.1,x.2.2])
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

lemma Rich.limit {I : Type} [Finite I] {P : (E → ℝ) → Prop}
    {f : I → Angles → Coord} (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    {U : Set Angles} (hU : IsOpen U) (h : Rich P f U)
    {w : Angles} (hw : w ∈ U) (hn : ∀ i, f i w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set Angles, IsOpen W ∧ W.Nonempty ∧
      Rich (Limited (fun i => unit (vec (f i w))) ε P) f W := by
  let c := fun i => unit (vec (f i w))
  let N := ⋃ i, Metric.ball (c i) ε
  have hN : IsOpen N := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hnear : ∀ᶠ a in 𝓝 w, ∀ i, unit (vec (f i a)) ∈ N := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun a => unit (vec (f i a))) w :=
      (smooth_unit (vec_ne (hn i))).continuousAt.comp (f := fun a => vec (f i a))
        (vec_cont.continuousAt.comp (ha _ w (mem_univ w)).continuousAt)
    exact hc.preimage_mem_nhds (hN.mem_nhds (mem_iUnion.mpr ⟨i,Metric.mem_ball_self hε⟩))
  have hu : ∀ᶠ a in 𝓝 w, a ∈ U ∧ ∀ i, unit (vec (f i a)) ∈ N :=
    Eventually.and (hU.mem_nhds hw) hnear
  obtain ⟨W,hs,ho,hw'⟩ := mem_nhds_iff.mp hu
  refine ⟨W,ho,⟨w,hw'⟩,?_⟩
  intro a ha' V hv hh
  obtain ⟨b,hb,hp,hb'⟩ := h a (hs ha').1 (V ∩ N) (hv.inter hN)
    (fun i => ⟨hh i,(hs ha').2 i⟩)
  refine ⟨b,⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,?_⟩,hp,hb'.trans inter_subset_left⟩
  intro x hx
  have hmem : x ∈ ⋃ i, Metric.ball (c i) ε := (hb' (subset_tsupport b hx)).2
  obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
  exact ⟨i,Metric.mem_ball.mp hi⟩

lemma Keeps.mono {P Q : (E → ℝ) → Prop} {a : E} (h : Keeps P a)
    (hq : ∀ f, Q f → P f) : Keeps Q a := by
  refine ⟨fun f hf => h.1 f (hq _ hf),?_⟩
  rcases h.2 with hh|⟨hv,hw⟩
  · exact Or.inl fun f hf => hh f (hq f hf)
  · exact Or.inr ⟨fun f hf => hv f (hq f hf),fun f hf => hw f (hq f hf)⟩

theorem orbit_geometry {n : ℕ} (a : Fin n → E)
    (sep : ∀ i j, a i = a j ∨ a i = -a j → i = j) (norm : ∀ i, ‖a i‖ = 1)
    (P : (E → ℝ) → Prop) (zero : P 0) (keep : ∀ i, Keeps P (a i))
    {I : Type} [Finite I] (e : I) (f : I → Angles → Coord) (he : f e = base)
    (hs : ∀ i, spans (f i)) (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    {U : Set Angles} (hU : IsOpen U) (hn : U.Nonempty) (hr : Rich P f U)
    (hne : ∀ w ∈ U, ∀ i, f i w ≠ 0)
    (ht : ∀ d : E, ‖d‖ = 1 → (¬ ∃ i, d = a i ∨ d = -a i) →
      ∀ i, i ≠ e → ∃ w, det (xyz d) (base w) (f i w) ≠ 0) : Nonempty (Geometry n) := by
  let d := fun p : Fin n × Bool => if p.2 then a p.1 else -a p.1
  have hd (p) : ‖d p‖ = 1 := by unfold d; split <;> simp [norm]
  obtain ⟨w,hw,v,hv⟩ := generic_center d hd f hs ha hU hn
  let c := fun i => unit (vec (f i w))
  have hc := eventually_all.mpr fun p => clean_tube c P (hd p) (hv p)
  obtain ⟨ε,hc',hε⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  obtain ⟨W,hW,hW',hr'⟩ := hr.limit ha hU hw (hne w hw) (show 0 < ε from hε)
  refine ⟨⟨a,sep,norm,Limited c ε P,⟨zero,fun _ h => (h rfl).elim⟩,
    fun i => (keep i).mono (fun _ h => h.1),?_,?_⟩⟩
  · intro x hx
    by_cases h : ∃ i, x = a i ∨ x = -a i
    · exact Or.inl h
    exact Or.inr (orbit_visible e f he hs ha W hW hW' hr' hx (ht x hx h))
  · rintro i x (rfl|rfl)
    · exact hc' (i,true)
    · exact hc' (i,false)

end Series

namespace Series
open Rays

/-- Only local regularity on the open orbit region is needed. The
transforms can be singular at the equator or the poles. -/
lemma average_rich {I : Type} [Fintype I] (e : I) (T : I → E → E)
    (hT : ∀ x, T e x = x) (O : Set E) (ho : IsOpen O)
    (hs : ∀ i, ∀ x ∈ O, ContDiffAt ℝ 2 (T i) x)
    (hi : ∀ i x, T i x ∈ O → ∃ j, T j (T i x) = x)
    (P : (E → ℝ) → Prop)
    (hp : ∀ b : E → ℝ, tsupport (fun x => ∑ i, b (T i x)) ⊆ O →
      P (fun x => ∑ i, b (T i x)))
    {U : Set Angles} (f : I → Angles → Coord)
    (hc : ∀ w ∈ U, ∀ i, T i (unit (vec (base w))) = unit (vec (f i w)))
    (hn : ∀ w ∈ U, ∀ i, unit (vec (f i w)) ∈ O) : Rich P f U := by
  classical
  intro w hw V hv hm
  let x := unit (vec (base w))
  have hx : x ∈ O := by
    have h : T e x ∈ O := by unfold x; rw [hc w hw]; exact hn w hw e
    rwa [hT] at h
  have hh : ∀ᶠ y in 𝓝 x, y ∈ O ∧ ∀ i, T i y ∈ O ∩ V := by
    refine Eventually.and (ho.mem_nhds hx) (eventually_all.mpr fun i => ?_)
    exact (hs i x hx).continuousAt.preimage_mem_nhds
      ((ho.inter hv).mem_nhds (by unfold x; rw [hc w hw i]; exact ⟨hn w hw i,hm i⟩))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  let b : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  let B : E → ℝ := fun y => ∑ i, b (T i y)
  let K := ⋃ i, T i '' Metric.closedBall x r
  have hk : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_closedBall x r).image_of_continuousOn
      (fun y hy => (hs i y (hr' hy).1).continuousAt.continuousWithinAt)
  have hsub : K ⊆ O ∩ V := by
    intro y hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact (hr' hz).2 i
  have hb : tsupport B ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    obtain ⟨i,_,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ i, b (T i y)) ≠ 0 from hy)
    have hmem : T i y ∈ Metric.closedBall x r := by
      have ht := subset_tsupport (⇑b) (show T i y ∈ Function.support (⇑b) from hi')
      rwa [b.tsupport_eq] at ht
    obtain ⟨j,hj⟩ := hi i y (hr' hmem).1
    exact mem_iUnion.mpr ⟨j,_,hmem,hj⟩
  have ho' : tsupport B ⊆ O := hb.trans (hsub.trans inter_subset_left)
  have hreg : ContDiff ℝ 2 B := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport B
    · exact ContDiffAt.sum (f := fun i z => b (T i z)) fun i _ =>
        b.contDiffAt.comp (f := T i) y (hs i y (ho' hy))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hy)
  refine ⟨B,⟨hreg,hk.of_isClosed_subset (isClosed_tsupport _) hb,
    fun y => Finset.sum_nonneg fun _ _ => b.nonneg,hp b ho'⟩,?_,
    hb.trans (hsub.trans inter_subset_right)⟩
  have he : b (T e x) = 1 := by
    rw [hT]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact (zero_lt_one.trans_eq he.symm).trans_le
    (Finset.single_le_sum (f := fun i => b (T i x)) (fun _ _ => b.nonneg) (Finset.mem_univ e))

end Series

namespace Series.Dih

open Axes Rays

variable {m : ℕ} [NeZero m]

def theta (k : Fin m) := 2 * angle m k.val
def C (k : Fin m) := Real.cos (theta k)
def S (k : Fin m) := Real.sin (theta k)

omit [NeZero m] in
lemma cs (k : Fin m) : C k ^ 2 + S k ^ 2 = 1 := Real.cos_sq_add_sin_sq _

lemma sub_cs (i j : Fin m) :
    C (i-j) = C i * C j + S i * S j ∧ S (i-j) = S i * C j - C i * S j := by
  have h : theta (i-j) = theta i - theta j + (if j ≤ i then 0 else 2 * Real.pi) := by
    have ht := congrArg (fun x : ℤ => (x : ℝ)) (Fin.intCast_val_sub_eq_sub_add_ite i j)
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    unfold theta angle
    split <;> rename_i he
    · rw [if_pos he] at ht
      push_cast at ht
      rw [ht]
      ring
    · rw [if_neg he] at ht
      push_cast at ht
      rw [ht]
      field_simp
  unfold C S
  rw [h]
  split <;> simp only [add_zero,Real.sin_add_two_pi,Real.cos_add_two_pi,
    Real.cos_sub,Real.sin_sub,and_self]

lemma sin_ne {k : Fin m} (hm : Odd m) (hk : k ≠ 0) : S k ≠ 0 := by
  intro h
  obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp h
  have h₀ : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hh : (z : ℝ) * m = 2 * k.val := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    calc
      (z : ℝ) * m * Real.pi = (z * Real.pi) * m := by ring
      _ = 2 * k.val * Real.pi := by rw [hz]; unfold theta angle; field_simp
  have hh' : z * (m : ℤ) = 2 * k.val := by exact_mod_cast hh
  have hp : 0 < k.val := Nat.pos_of_ne_zero (fun e => hk (Fin.ext e))
  have hq : (k.val : ℤ) < m := by exact_mod_cast k.isLt
  have hz' : 0 < z := pos_of_mul_pos_left (by rw [hh']; omega : 0 < z * (m : ℤ))
    (Int.natCast_nonneg _)
  have hz'' : z < 2 := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg m)
    omega
  rw [show z = 1 by omega,one_mul] at hh'
  obtain ⟨r,hr⟩ := hm
  omega

def sign (s : Bool) : ℝ := if s then -1 else 1

def action (k : Fin m) (s : Bool) (x : E) : E :=
  !₂[C k * x 0 + S k * x 1, sign s * (C k * x 1 - S k * x 0), sign s * x 2]

lemma identity (x : E) : action (0 : Fin m) false x = x := by
  ext i
  fin_cases i <;> simp [action,sign,C,S,theta,angle]

lemma right_flip (k i : Fin m) (s : Bool) (x : E) :
    action k s (action i true x) = action (i-k) (!s) x := by
  obtain ⟨hc,hs⟩ := sub_cs i k
  ext j
  fin_cases j <;> cases s <;> simp [action,sign,hc,hs] <;> ring

omit [NeZero m] in
lemma reflection (i : Fin m) (x : E) :
    (Submodule.span ℝ {horizontal (angle m i.val)}).reflection x = action i true x := by
  rw [Submodule.reflection_singleton_apply,norm_horizontal]
  have h : Real.sin (angle m i.val)^2 + Real.cos (angle m i.val)^2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [PiLp.inner_apply]
  ext j
  fin_cases j <;>
    simp [action,sign,C,S,theta,horizontal,Fin.sum_univ_succ,Real.cos_two_mul,
      Real.sin_two_mul,two_smul]
  · ring
  · linear_combination 2 * x 1 * h

lemma left_inverse (k : Fin m) (s : Bool) :
    ∃ j : Fin m, ∀ x, action j s (action k s x) = x := by
  cases s with
  | true =>
    exact ⟨k,fun x => by rw [right_flip,sub_self]; exact identity _⟩
  | false =>
    refine ⟨-k,fun x => ?_⟩
    have h := right_flip (0 : Fin m) k true x
    rw [sub_zero] at h
    change action 0 true (action k true x) = action k false x at h
    rw [← h,right_flip,zero_sub,neg_neg,right_flip,sub_self]
    exact identity _

lemma act_smooth (k : Fin m) (s : Bool) : ContDiff ℝ 2 (action k s) := by
  let T := (Submodule.span ℝ {horizontal (angle m k.val)}).reflection
  have h : ContDiff ℝ 2 (action k true) := by
    rw [show action k true = T from funext fun x => (reflection k x).symm]
    exact T.toContinuousLinearEquiv.contDiff
  cases s with
  | true => exact h
  | false =>
    let A := (Submodule.span ℝ {horizontal (angle m 0)}).reflection
    have h' : action k false = A ∘ action k true := by
      funext x
      change action k false x = (Submodule.span ℝ {horizontal (angle m (0 : Fin m).val)}).reflection _
      rw [reflection,right_flip,sub_zero]
      rfl
    rw [h']
    exact A.toContinuousLinearEquiv.contDiff.comp h

omit [NeZero m] in
lemma act_smul (k : Fin m) (s : Bool) (r : ℝ) (x : E) :
    action k s (r • x) = r • action k s x := by
  ext i
  fin_cases i <;> simp [action] <;> ring

omit [NeZero m] in
lemma act_fixed (i : Fin m) {d : E} (hd : ‖d‖ = 1)
    (h : C i * d 0 + S i * d 1 = d 0 ∧ S i * d 0 - C i * d 1 = d 1 ∧ d 2 = 0) :
    d = horizontal (angle m i.val) ∨ d = -horizontal (angle m i.val) := by
  have he : (Submodule.span ℝ {horizontal (angle m i.val)}).reflection d = d := by
    rw [reflection]
    ext j
    fin_cases j
    · exact h.1
    · change (-1 : ℝ) * (C i * d 1 - S i * d 0) = d 1
      linarith [h.2.1]
    · change (-1 : ℝ) * d 2 = d 2
      rw [h.2.2,mul_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.reflection_eq_self_iff d).mp he)
  rw [← hc,norm_smul,norm_horizontal,mul_one,Real.norm_eq_abs] at hd
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hd with h|h
  · exact Or.inl (by rw [← hc,h,one_smul])
  · exact Or.inr (by rw [← hc,h,neg_smul,one_smul])

end Series.Dih

namespace Series.Dih

open Axes Rays

def flat (x : E) : E := x - x 2 • vertical
def regular : Set E := {x | x 2 ≠ 0 ∧ flat x ≠ 0}

def J (x : E) : E :=
  -(‖x 2‖ / ‖flat x‖) • flat x + (‖flat x‖ / ‖x 2‖ * x 2) • vertical

lemma flat_add (x y : E) : flat (x+y) = flat x + flat y := by
  rw [flat,flat,flat,PiLp.add_apply,add_smul]
  module

lemma flat_smul (s : ℝ) (x : E) : flat (s • x) = s • flat x := by
  rw [flat,flat,PiLp.smul_apply,smul_eq_mul,mul_smul,smul_sub]

lemma flat_id (x : E) (h : x 2 = 0) : flat x = x := by simp [flat,h]
lemma flat_two (x : E) : flat x 2 = 0 := by simp [flat,vertical]
lemma flat_v : flat vertical = 0 := by simp [flat,vertical]

lemma flat_smooth : ContDiff ℝ 2 flat := by
  unfold flat
  fun_prop

lemma regular_open : IsOpen regular :=
  (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    continuous_const).isOpen_compl.inter
      (isClosed_eq flat_smooth.continuous continuous_const).isOpen_compl

lemma J_smooth {x : E} (hx : x ∈ regular) : ContDiffAt ℝ 2 J x := by
  have hc : ContDiffAt ℝ 2 (fun z : E => z 2) x := by fun_prop
  have hh := hc.norm ℝ hx.1
  have hf := flat_smooth.contDiffAt.norm ℝ hx.2
  exact ((hh.div hf (norm_ne_zero_iff.mpr hx.2)).neg.smul flat_smooth.contDiffAt).add
    (((hf.div hh (norm_ne_zero_iff.mpr hx.1)).mul hc).smul contDiffAt_const)

lemma J_two (x : E) : J x 2 = ‖flat x‖ / ‖x 2‖ * x 2 := by
  simp [J,flat_two,vertical]

lemma flat_J (x : E) : flat (J x) = -(‖x 2‖ / ‖flat x‖) • flat x := by
  rw [J,flat_add,flat_smul,flat_smul,flat_v,smul_zero,add_zero,flat_id _ (flat_two x)]

lemma J_reg (x : E) : J x ∈ regular ↔ x ∈ regular := by
  change J x 2 ≠ 0 ∧ flat (J x) ≠ 0 ↔ x 2 ≠ 0 ∧ flat x ≠ 0
  rw [J_two,flat_J]
  simp only [ne_eq,mul_eq_zero,div_eq_zero_iff,norm_eq_zero,smul_eq_zero,neg_eq_zero]
  tauto

lemma J_twice {x : E} (hx : x ∈ regular) : J (J x) = x := by
  have hh := norm_ne_zero_iff.mpr hx.1
  have hf := norm_ne_zero_iff.mpr hx.2
  have h₁ : ‖J x 2‖ = ‖flat x‖ := by
    rw [J_two,norm_mul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hh]
  have h₂ : ‖flat (J x)‖ = ‖x 2‖ := by
    rw [flat_J,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hf]
  change -(‖J x 2‖ / ‖flat (J x)‖) • flat (J x) +
    (‖flat (J x)‖ / ‖J x 2‖ * J x 2) • vertical = x
  rw [h₁,h₂,J_two,flat_J,smul_smul,neg_mul_neg,← mul_assoc,
    show ‖flat x‖ / ‖x 2‖ * (‖x 2‖ / ‖flat x‖) = 1 by field_simp,
    show ‖x 2‖ / ‖flat x‖ * (‖flat x‖ / ‖x 2‖) = 1 by field_simp,
    one_smul,one_mul,flat,sub_add_cancel]

lemma J_meridian (v : E) (hv : ‖v‖ = 1) (h : v 2 = 0)
    (b : E) (hb : b ∈ ({vertical,-vertical} : Set E))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    J (s • b + t • v) = t • b + s • (-v) := by
  have hn : ‖b 2‖ = 1 ∧ flat b = 0 ∧ b 2 • vertical = b := by
    simp only [mem_insert_iff,mem_singleton_iff] at hb
    rcases hb with rfl|rfl <;> simp [flat,vertical]
  have hf : flat (s • b + t • v) = t • v := by
    rw [flat_add,flat_smul,flat_smul,hn.2.1,smul_zero,zero_add,flat_id _ h]
  have hz : (s • b + t • v) 2 = s * b 2 := by simp [h]
  rw [J,hf,hz,norm_smul,hv,Real.norm_of_nonneg ht.le,mul_one,
    norm_mul,Real.norm_of_nonneg hs.le,hn.1,mul_one,smul_smul,neg_mul,
    div_mul_cancel₀ _ ht.ne',← mul_assoc,div_mul_cancel₀ _ hs.ne',
    mul_smul,hn.2.2,neg_smul,smul_neg,add_comm]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma act_add (k : Fin m) (s : Bool) (x y : E) :
    action k s (x+y) = action k s x + action k s y := by
  ext i
  fin_cases i <;> simp [action] <;> ring

lemma act_norm (k : Fin m) (s : Bool) (x : E) : ‖action k s x‖ = ‖x‖ := by
  have hh (i : Fin m) (y : E) : ‖action i true y‖ = ‖y‖ := by
    rw [← reflection,LinearIsometryEquiv.norm_map]
  cases s
  · have he := right_flip (0 : Fin m) k true x
    rw [sub_zero] at he
    change action 0 true (action k true x) = action k false x at he
    rw [← he,hh,hh]
  · exact hh _ _

omit [NeZero m] in
lemma act_two (k : Fin m) (s : Bool) (x : E) : action k s x 2 = sign s * x 2 := rfl
omit [NeZero m] in
lemma act_v (k : Fin m) (s : Bool) : action k s vertical = sign s • vertical := by
  ext i
  fin_cases i <;> simp [action,vertical]

omit [NeZero m] in
lemma act_flat (k : Fin m) (s : Bool) (x : E) : flat (action k s x) = action k s (flat x) := by
  rw [flat,flat,act_two,sub_eq_add_neg,sub_eq_add_neg,← neg_smul,← neg_smul,act_add,
    act_smul,act_v,smul_smul]
  rw [show -(sign s * x 2) = -(x 2) * sign s by ring]

lemma act_reg (k : Fin m) (s : Bool) (x : E) : action k s x ∈ regular ↔ x ∈ regular := by
  have h : sign s ≠ 0 := by cases s <;> norm_num [sign]
  have he : action k s (flat x) ≠ 0 ↔ flat x ≠ 0 := by
    rw [← norm_ne_zero_iff,act_norm,norm_ne_zero_iff]
  change action k s x 2 ≠ 0 ∧ flat (action k s x) ≠ 0 ↔ x 2 ≠ 0 ∧ flat x ≠ 0
  rw [act_two,act_flat,he]
  simp [h]

lemma commute (k : Fin m) (s : Bool) (x : E) : J (action k s x) = action k s (J x) := by
  have h : ‖sign s‖ = 1 := by cases s <;> norm_num [sign]
  rw [J,J,act_flat,act_norm,act_two,norm_mul,h,one_mul,act_add,act_smul,act_smul,act_v]
  module

end Series.Dih

namespace Series.Dih
open Axes Rays

variable {m : ℕ} [NeZero m]

abbrev Switch (v : Bool) := {b : Bool // b = true → v = true}
abbrev Copies (m : ℕ) (v : Bool) := Fin m × Bool × Switch v

def start (m : ℕ) [NeZero m] (v : Bool) : Copies m v := (0,false,⟨false,by simp⟩)

variable {v : Bool}

def copyMap (i : Copies m v) (x : E) :=
  if i.2.2.val then J (action i.1 i.2.1 x) else action i.1 i.2.1 x

lemma start_apply (x : E) : copyMap (start m v) x = x := identity _

lemma copy_smooth (i : Copies m v) (x : E) (h : x ∈ regular) :
    ContDiffAt ℝ 2 (copyMap i) x := by
  by_cases he : i.2.2.val = true
  · have eq : copyMap i = J ∘ action i.1 i.2.1 := by
      funext z
      simp only [copyMap,he,↓reduceIte,Function.comp_apply]
    rw [eq]
    exact (J_smooth ((act_reg i.1 i.2.1 x).mpr h)).comp (f := action i.1 i.2.1) x
      (act_smooth _ _).contDiffAt
  · have eq : copyMap i = action i.1 i.2.1 := by
      funext z
      simp only [copyMap,if_neg he]
    rw [eq]
    exact (act_smooth _ _).contDiffAt

lemma copy_inverse (i : Copies m v) (x : E) (h : copyMap i x ∈ regular) :
    ∃ j : Copies m v, copyMap j (copyMap i x) = x := by
  obtain ⟨k,s,b⟩ := i
  obtain ⟨l,hl⟩ := left_inverse k s
  refine ⟨(l,s,b),?_⟩
  by_cases he : b.val = true
  · simp only [copyMap,he,↓reduceIte] at h ⊢
    rw [commute l s (J (action k s x)),J_twice ((J_reg _).mp h),hl]
  · simpa only [copyMap,if_neg he] using hl x

def flip (j : Fin m) : Equiv.Perm (Copies m v) where
  toFun p := (j-p.1,!p.2.1,p.2.2)
  invFun p := (j-p.1,!p.2.1,p.2.2)
  left_inv := by rintro ⟨k,s,b⟩; simp
  right_inv := by rintro ⟨k,s,b⟩; simp

def toggle (h : v = true) : Equiv.Perm (Copies m v) where
  toFun p := (p.1,p.2.1,⟨!p.2.2.val,fun _ => h⟩)
  invFun p := (p.1,p.2.1,⟨!p.2.2.val,fun _ => h⟩)
  left_inv := by rintro ⟨k,s,⟨b,hb⟩⟩; simp
  right_inv := by rintro ⟨k,s,⟨b,hb⟩⟩; simp

def Profile (m : ℕ) [NeZero m] (v : Bool) (b : E → ℝ) :=
  tsupport b ⊆ regular ∧ (∀ j : Fin m, ∀ x, b (action j true x) = b x) ∧
    (v = true → ∀ x ∈ regular, b (J x) = b x)

lemma avg_profile (b : E → ℝ)
    (h : tsupport (fun x => ∑ i : Copies m v, b (copyMap i x)) ⊆ regular) :
    Profile m v (fun x => ∑ i : Copies m v, b (copyMap i x)) := by
  refine ⟨h,?_,?_⟩
  · intro j x
    apply Fintype.sum_equiv (flip j)
    rintro ⟨k,s,l⟩
    change b (copyMap (k,s,l) (action j true x)) = b (copyMap (j-k,!s,l) x)
    unfold copyMap
    dsimp only
    rw [right_flip]
  · intro hv x hx
    apply Fintype.sum_equiv (toggle hv)
    rintro ⟨k,s,⟨l,hl⟩⟩
    cases l
    · change b (action k s (J x)) = b (J (action k s x))
      rw [commute]
    · change b (J (action k s (J x))) = b (action k s x)
      rw [← commute,J_twice ((act_reg k s x).mpr hx)]

lemma off {b : E → ℝ} (hb : Profile m v b) {x : E} (h : x ∉ regular) : b x = 0 :=
  Classical.byContradiction fun he => h (hb.1 (subset_tsupport b he))

lemma keep_horiz (k : Fin m) : Keeps (Profile m v) (horizontal (angle m k)) := by
  refine ⟨fun b hb => ⟨off hb ?_,off hb ?_⟩,Or.inl ?_⟩
  · exact fun h => h.1 rfl
  · exact fun h => h.1 (by simp [horizontal])
  · intro b hb x
    rw [reflection]
    exact hb.2.1 _ _

lemma perp_v {x : E} (h : inner ℝ x vertical = 0) : x 2 = 0 := by
  rw [PiLp.inner_apply] at h
  simpa [vertical,Fin.sum_univ_succ] using h

lemma keep_vert : Keeps (Profile m true) vertical := by
  refine ⟨fun b hb => ⟨off hb (fun h => h.2 flat_v),off hb ?_⟩,Or.inr ⟨?_,?_⟩⟩
  · exact fun h => h.2 (by simp [flat,vertical])
  · exact fun _ hb _ _ ho => off hb (fun h => h.1 (perp_v ho))
  · intro f hf w hw ho a ha s t hs ht
    have he := perp_v ho
    have ha' : a 2 ≠ 0 ∧ flat a = 0 := by
      simp only [mem_insert_iff,mem_singleton_iff] at ha
      rcases ha with rfl|rfl <;> simp [flat,vertical]
    have hx : s • a + t • w ∈ regular := by
      constructor
      · simp [he,hs.ne',ha'.1]
      · rw [flat_add,flat_smul,flat_smul,ha'.2,smul_zero,zero_add,flat_id _ he]
        exact smul_ne_zero ht.ne' (unit_ne hw)
    rw [← J_meridian w hw he a ha s t hs ht]
    exact (hf.2.2 rfl _ hx).symm

end Series.Dih

namespace Series.Dih

open Axes Rays

variable {m : ℕ} [NeZero m] {v : Bool}

def pair (k : Fin m) (s : Bool) (u : ℝ × ℝ) : ℝ × ℝ :=
  (C k * u.1 + S k * u.2,sign s * (C k * u.2 - S k * u.1))

def applyC (k : Fin m) (s : Bool) (x : Coord) : Coord :=
  let p := pair k s (x.1,x.2.1)
  (p.1,p.2,sign s * x.2.2)

def high (w : Angles) : Coord := (-w.2 * Real.cos w.1,-w.2 * Real.sin w.1,1)

def F (i : Copies m v) (w : Angles) : Coord :=
  applyC i.1 i.2.1 (if i.2.2.val then high w else base w)

lemma F_start : F (start m v) = base := by
  funext w
  simp [F,start,applyC,pair,sign,C,S,theta,angle,base]

lemma high_spans : spans high := by
  intro x y z h
  have hz : z = 0 := by simpa [high] using h (0,0)
  exact ⟨by simpa [high,hz] using h (0,1),by simpa [high,hz] using h (Real.pi/2,1),hz⟩

omit [NeZero m] in
lemma F_spans (i : Copies m v) : spans (F i) := by
  let g : Angles → Coord := fun w => if i.2.2.val then high w else base w
  have hs : spans g := by
    unfold g
    by_cases h : i.2.2.val = true
    · simpa only [h,↓reduceIte] using high_spans
    · simpa only [if_neg h] using base_spans
  intro a b c h
  let k := i.1
  let e := sign i.2.1
  have he : e ≠ 0 := by unfold e sign; split <;> norm_num
  obtain ⟨hx,hy,hz⟩ := hs (a*C k-b*e*S k) (a*S k+b*e*C k) (c*e) (by
    intro w
    have hh := h w
    change a * (C k * (g w).1 + S k * (g w).2.1) +
      b * (e * (C k * (g w).2.1 - S k * (g w).1)) + c * (e * (g w).2.2) = 0 at hh
    linear_combination hh)
  refine ⟨?_,?_,(mul_eq_zero.mp hz).resolve_right he⟩
  · linear_combination C k * hx + S k * hy - a * cs k
  · refine (mul_eq_zero.mp (show b*e = 0 from ?_)).resolve_right he
    linear_combination C k * hy - S k * hx - b*e * cs k

omit [NeZero m] in
lemma F_analytic (i : Copies m v) : AnalyticOnNhd ℝ (F i) univ := by
  intro w _
  let g : Angles → Coord := fun a => if i.2.2.val then high a else base a
  have hg : AnalyticAt ℝ g w := by
    unfold g
    by_cases h : i.2.2.val = true
    · simp only [h,↓reduceIte]
      have h₁ : AnalyticAt ℝ (fun z : Angles => -z.2) w := analyticAt_snd.neg
      exact (h₁.mul (Real.analyticAt_cos.comp analyticAt_fst)).prod
        ((h₁.mul (Real.analyticAt_sin.comp analyticAt_fst)).prod analyticAt_const)
    · simp only [if_neg h]
      exact base_analytic w (mem_univ _)
  have x := analyticAt_fst.comp hg
  have y := analyticAt_fst.comp (analyticAt_snd.comp hg)
  have z := analyticAt_snd.comp (analyticAt_snd.comp hg)
  have hc : AnalyticAt ℝ (fun _ => C i.1) w := analyticAt_const
  have hs : AnalyticAt ℝ (fun _ => S i.1) w := analyticAt_const
  have he : AnalyticAt ℝ (fun _ => sign i.2.1) w := analyticAt_const
  exact ((hc.mul x).add (hs.mul y)).prod ((he.mul ((hc.mul y).sub (hs.mul x))).prod (he.mul z))

lemma act_unit (k : Fin m) (s : Bool) (x : E) :
    action k s (unit x) = unit (action k s x) := by rw [unit,act_smul,unit,act_norm]

omit [NeZero m] in
lemma as_vec (i : Copies m v) (w : Angles) :
    vec (F i w) = action i.1 i.2.1 (if i.2.2.val then vec (high w) else vec (base w)) := by
  unfold F
  split <;> rfl

lemma low_decomp (w : Angles) : vec (base w) = w.2 • vertical + horizontal w.1 := by
  ext j
  fin_cases j <;> simp [vec,base,vertical,horizontal]

lemma high_decomp (w : Angles) : vec (high w) = vertical + w.2 • (-horizontal w.1) := by
  ext j
  fin_cases j <;> simp [vec,high,vertical,horizontal]

lemma low_reg (w : Angles) (hw : 0 < w.2) : vec (base w) ∈ regular := by
  refine ⟨hw.ne',?_⟩
  rw [low_decomp,flat_add,flat_smul,flat_v,smul_zero,zero_add,flat_id _ (by rfl)]
  exact unit_ne (norm_horizontal _)

lemma high_low (w : Angles) (hw : 0 < w.2) : J (vec (base w)) = vec (high w) := by
  simpa only [low_decomp,high_decomp,one_smul] using
    J_meridian (horizontal w.1) (norm_horizontal _) rfl vertical (by simp)
      w.2 1 hw zero_lt_one

lemma J_unit_low (w : Angles) (hw : 0 < w.2) :
    J (unit (vec (base w))) = unit (vec (high w)) := by
  have hh : ‖vec (base w)‖ = ‖vec (high w)‖ := by
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,PiLp.inner_apply,PiLp.inner_apply]
    congr 1
    simp [Fin.sum_univ_succ,vec,base,high]
    linear_combination (1-w.2^2) * Real.sin_sq_add_cos_sq w.1
  have hp : 0 < ‖vec (base w)‖ := norm_pos_iff.mpr (by
    intro he
    have ht := (low_reg w hw).1
    exact ht (by rw [he]; rfl))
  let r := ‖vec (base w)‖⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  rw [unit,unit,← hh]
  change J (r • vec (base w)) = r • vec (high w)
  rw [low_decomp,high_decomp,smul_add,smul_add,smul_smul,smul_smul]
  exact J_meridian (horizontal w.1) (norm_horizontal _) rfl vertical (by simp)
    _ _ (mul_pos hr hw) hr

lemma F_unit (i : Copies m v) (w : Angles) (hw : 0 < w.2) :
    copyMap i (unit (vec (base w))) = unit (vec (F i w)) := by
  rw [as_vec,copyMap]
  split
  · rw [commute,J_unit_low w hw,act_unit]
  · exact act_unit _ _ _

lemma F_reg (i : Copies m v) (w : Angles) (hw : 0 < w.2) : vec (F i w) ∈ regular := by
  rw [as_vec,act_reg]
  split
  · rw [← high_low w hw,J_reg]
    exact low_reg _ hw
  · exact low_reg _ hw

lemma F_ne (i : Copies m v) (w : Angles) (hw : 0 < w.2) : vec (F i w) ≠ 0 := by
  intro he
  exact (F_reg i w hw).1 (by rw [he]; rfl)

lemma rich : Rich (Profile m v) (F (m := m) (v := v)) {w | 0 < w.2} := by
  refine average_rich (start m v) copyMap start_apply regular regular_open copy_smooth copy_inverse
    _ avg_profile _ (fun w hw i => F_unit i w hw) ?_
  intro w hw i
  have h := F_reg i w hw
  have hn := inv_ne_zero (norm_ne_zero_iff.mpr (F_ne i w hw))
  constructor
  · rw [unit,PiLp.smul_apply]
    exact smul_ne_zero hn h.1
  · rw [unit,flat_smul]
    exact smul_ne_zero hn h.2

end Series.Dih

namespace Series.Dih
open Axes Rays

variable {m n : ℕ} [NeZero m] {v : Bool}

lemma vertical_of_xy {d : E} (hd : ‖d‖ = 1) (hx : d 0 = 0) (hy : d 1 = 0) :
    d = vertical ∨ d = -vertical := by
  have he : d = d 2 • vertical := by
    ext i
    fin_cases i <;> simp [vertical,hx,hy]
  have ha : ‖d 2‖ = 1 := by
    have h := congrArg norm he
    rw [hd,norm_smul,norm_vertical,mul_one] at h
    exact h.symm
  rw [Real.norm_eq_abs] at ha
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h|h
  · exact Or.inl (he.trans (by rw [h,one_smul]))
  · exact Or.inr (he.trans (by rw [h,neg_smul,one_smul]))

lemma tests (hm : Odd m) (hmn : m ≤ n) (hv : v = true ↔ m < n)
    (d : E) (hd : ‖d‖ = 1) (ha : ¬ ∃ i : Fin n, d = axis m i ∨ d = -axis m i)
    (i : Copies m v) (hi : i ≠ start m v) :
    ∃ w, det (xyz d) (base w) (F i w) ≠ 0 := by
  obtain ⟨k,s,⟨b,hb⟩⟩ := i
  cases b
  · cases s
    · have hk : k ≠ 0 := by
        intro h
        subst k
        exact hi rfl
      obtain ⟨w,hw⟩ := turn_test (xyz_ne (unit_ne hd)) (c := C k)
        (neg_ne_zero.mpr (sin_ne hm hk))
      refine ⟨w,?_⟩
      have he : F (v := v) (k,false,⟨false,hb⟩) w =
          (C k*Real.cos w.1 - -S k*Real.sin w.1,
           -S k*Real.cos w.1 + C k*Real.sin w.1,w.2) := by
        simp [F,applyC,pair,sign,base]
        ring
      rw [he]
      exact hw
    · have hn : ¬ (C k * d 0 + S k * d 1 = d 0 ∧ S k * d 0 - C k * d 1 = d 1 ∧ d 2 = 0) := by
        intro h
        apply ha
        refine ⟨⟨k.val,k.isLt.trans_le hmn⟩,?_⟩
        simpa only [axis,if_pos k.isLt] using act_fixed k hd h
      obtain ⟨w,hw⟩ := reflection_test (d := xyz d) (cs k) hn
      refine ⟨w,?_⟩
      have he : F (v := v) (k,true,⟨false,hb⟩) w =
          (C k*Real.cos w.1 + S k*Real.sin w.1,
           S k*Real.cos w.1 - C k*Real.sin w.1,-w.2) := by
        simp [F,applyC,pair,sign,base]
      rw [he]
      exact hw
  · have hn : ¬ ((xyz d).1 = 0 ∧ (xyz d).2.1 = 0) := by
      rintro ⟨hx,hy⟩
      apply ha
      refine ⟨⟨m,hv.mp (hb rfl)⟩,?_⟩
      simpa [axis] using vertical_of_xy hd hx hy
    obtain ⟨w,hw⟩ := meridian_test (σ := sign s) (by unfold sign; split <;> norm_num)
      (pair k s) hn
    refine ⟨w,?_⟩
    have he : F (v := v) (k,s,⟨true,hb⟩) w =
        (-w.2 * (pair k s (Real.cos w.1,Real.sin w.1)).1,
         -w.2 * (pair k s (Real.cos w.1,Real.sin w.1)).2,sign s) := by
      simp [F,applyC,pair,high]
      constructor <;> ring
    rw [he]
    exact hw

theorem build (hm : Odd m) (hmn : m ≤ n) (hn : n ≤ m+1) (hv : v = true ↔ m < n) :
    Nonempty (Geometry n) := by
  have hP : Profile m v 0 := by
    refine ⟨?_,fun _ _ => rfl,fun _ _ _ => rfl⟩
    simp
  have hk (i : Fin n) : Keeps (Profile m v) (axis m i) := by
    unfold axis
    split
    · rename_i h
      exact keep_horiz ⟨i.val,h⟩
    · rename_i h
      have he : v = true := hv.mpr (by omega)
      rw [he]
      exact keep_vert
  refine orbit_geometry (axis m) (separated hn) (norm_axis m) (Profile m v) hP hk
    (start m v) F F_start F_spans F_analytic (U := {w | 0 < w.2})
    (isOpen_lt continuous_const continuous_snd) ⟨(0,1),show (0 : ℝ) < 1 from zero_lt_one⟩ rich ?_ (tests hm hmn hv)
  intro w hw i he
  apply F_ne i w hw
  rw [he]
  ext j
  fin_cases j <;> rfl

theorem positive (n : ℕ) (hn : 0 < n) : Nonempty (Geometry n) := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩ := he
    have h : Odd (n-1) := ⟨k-1,by omega⟩
    let : NeZero (n-1) := ⟨by omega⟩
    exact build (v := true) h (by omega) (by omega) (iff_of_true rfl (by omega))
  · let : NeZero n := ⟨hn.ne'⟩
    exact build (v := false) ho le_rfl (by omega) (by simp)

end Series.Dih

end
end SpecialSections

theorem OMA.solution : type_of% @OMA.S_mo_496649.main := by
  intro n
  cases n with
  | zero => exact SpecialSections.Series.no_special_chord
  | succ m =>
    exact (SpecialSections.Series.Dih.positive (m+1) (Nat.succ_pos _)).elim fun G => G.realize
