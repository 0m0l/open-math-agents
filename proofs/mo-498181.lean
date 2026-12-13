import OMAStatements.S_mo_498181

/-
Crux: relative simplicial approximation for a triangulated sphere.
For every natural number n, every type V, every T : SphereTriangulation n, every
C : PreAbstractSimplicialComplex V, and every f : T.Vertex → V simplicial into C,
suppose there exists a continuous F from the closed unit ball in EuclideanSpace ℝ
(Fin n) to V → ℝ satisfying the following conditions. For every ball point y,
F y is nonnegative at every vertex and there is a face s ∈ C.faces such that
∀ v : V, F y v ≠ 0 ↔ v ∈ s. There is one finite set A of vertices such that
∀ y v, v ∉ A → F y v = 0. For every x : Realization T.complex, the value of F
at T.homeo x is the barycentric pushforward of x under f. Then
HasBallExtension T C f.

Transfer the boundary map to the boundary of a standard simplex, and
subdivide until it has a simplicial approximation. Assign each maximal face to
one of the two complexes. Cone off the sphere face by face, extending in the
intersection wherever both assignments occur. Such a face has fewer vertices
than a maximal face of the standard sphere. The resulting continuous filling
gives the required extension on the original triangulation by the crux.

For the relative approximation, successively subdivide the cone. Glue a collar
for each subdivision of its boundary and put the subdivided cone at a smaller
radius. The open-star condition on each collar follows from projecting its stars
to the original boundary. The geometric ingredients are a uniform mesh bound under repeated
subdivision and the gluing of the collars to the core.

The quantitative mesh statement is as follows. For every finite type W, every
abstract simplicial complex K on W, every N : ℕ bounding the cardinalities
of the faces of K, and every m : ℕ, there is an m-fold
barycentric subdivision L with realization homeomorphism p to K. Set
d = (1 - (N : ℝ)⁻¹)^m. Every face of L has at most
N vertices, and for every x : Realization L and vertex v of L with x.val v ≠ 0,
the distance from p x to p of the realization vertex v is at most d.
The induction maintains affine vertex positions and the bound d on every
pair of vertices of each face.
-/

namespace OMA.MO498181

open OMA.S_mo_498181

universe u

private lemma int_le_conn_iff {V : Type u} (C : PreAbstractSimplicialComplex V)
    (k : ℤ) : (k : WithTop ℤ) ≤ conn C ↔ IsKConnected C k := by
  constructor
  · intro hk
    by_contra hn
    have hbound : conn C ≤ ((k - 1 : ℤ) : WithTop ℤ) := by
      unfold conn
      apply csSup_le
      · refine ⟨((-2 : ℤ) : WithTop ℤ), -2, ?_, rfl⟩
        intro i hi hj
        omega
      rintro _ ⟨j, hj, rfl⟩
      apply WithTop.coe_le_coe.mpr
      apply Int.le_sub_one_iff.mpr
      by_contra! hkj
      apply hn
      intro i hi hik
      exact hj i hi (hik.trans hkj)
    have := WithTop.coe_le_coe.mp (hk.trans hbound)
    omega
  · intro hk
    unfold conn
    exact le_csSup (OrderTop.bddAbove _) ⟨k, hk, rfl⟩

private lemma withTop_le_of_int_le {a b : WithTop ℤ}
    (h : ∀ k : ℤ, (k : WithTop ℤ) ≤ a → (k : WithTop ℤ) ≤ b) : a ≤ b := by
  by_contra! hab
  obtain ⟨m, rfl, hm⟩ := WithTop.lt_iff_exists_coe.mp hab
  have hnext : ((m + 1 : ℤ) : WithTop ℤ) ≤ a := by
    induction a using WithTop.recTopCoe with
    | top => exact le_top
    | coe j =>
      have := WithTop.coe_lt_coe.mp hm
      exact WithTop.coe_le_coe.mpr (by omega)
  have := WithTop.coe_le_coe.mp (h (m + 1) hnext)
  omega

private lemma le_conn_of_le_add_one {V : Type u} (C : PreAbstractSimplicialComplex V)
    {k : ℤ} (hk : (k : WithTop ℤ) ≤ conn C + 1) :
    ((k - 1 : ℤ) : WithTop ℤ) ≤ conn C := by
  have heq : ((k - 1 : ℤ) : WithTop ℤ) + 1 = (k : WithTop ℤ) := by
    norm_cast
    omega
  by_contra! h
  have hlt := (WithTop.add_lt_add_iff_right (z := (1 : WithTop ℤ)) (by simp)).2 h
  exact (not_lt_of_ge hk) (heq ▸ hlt)

private lemma ballExtension_mono {V : Type u} {C D : PreAbstractSimplicialComplex V}
    (hCD : C ≤ D) {n : ℕ} {T : SphereTriangulation n} {f : T.Vertex → V}
    (h : HasBallExtension T C f) : HasBallExtension T D f := by
  obtain ⟨W, hW, B, j, e, g, hj, he, hB, hg⟩ := h
  exact ⟨W, hW, B, j, e, g, hj, he, fun s hs => hCD (hB s hs), hg⟩

private noncomputable def realizationVertex {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) (w : W) : Realization K := by
  classical
  refine ⟨Pi.single w 1, single_mem_stdSimplex ℝ w,
    {w}, K.singleton_mem w, ?_⟩
  intro v hv
  by_contra hm
  exact hv (Pi.single_eq_of_ne (by simpa [eq_comm] using hm) 1)

private lemma zeroSphere_empty (T : SphereTriangulation 0) : IsEmpty T.Vertex := by
  have hs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ :=
    Metric.sphere_eq_empty_of_subsingleton (by norm_num)
  refine ⟨fun w => ?_⟩
  have hmem := (T.homeo (realizationVertex T.complex w)).property
  exact Set.eq_empty_iff_forall_notMem.mp hs _ hmem

open scoped BigOperators


private theorem support_nonempty {W : Type} [Fintype W] {x : W → ℝ}
    (hx : x ∈ stdSimplex ℝ W) : ∃ w, x w ≠ 0 := by
  by_contra! hz
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [hz] using hx.2)

private noncomputable def coordSupport {W : Type} [Fintype W] (x : W → ℝ) : Finset W := by
  classical
  exact Finset.univ.filter (fun w => x w ≠ 0)

@[simp] private lemma mem_coordSupport {W : Type} [Fintype W] {x : W → ℝ} {w : W} :
    w ∈ coordSupport x ↔ x w ≠ 0 := by
  classical
  simp [coordSupport]

private lemma support_mem_faces {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) (x : Realization K) :
    coordSupport x.val ∈ K.faces := by
  obtain ⟨s, hs, hsub⟩ := x.property.2
  obtain ⟨w, hw⟩ := support_nonempty x.property.1
  exact (K.isRelLowerSet_faces hs).2 (fun _ h => hsub _ (mem_coordSupport.mp h))
    ⟨w, mem_coordSupport.mpr hw⟩

private noncomputable def faceCenter {W : Type} [Fintype W] (K : AbstractSimplicialComplex W)
    {s : Finset W} (hs : s ∈ K.faces) : Realization K := by
  classical
  have hs0 : s.card ≠ 0 := Finset.card_ne_zero.mpr (K.isRelLowerSet_faces hs).1
  let x : W → ℝ := fun w => if w ∈ s then (s.card : ℝ)⁻¹ else 0
  have hsum : ∑ w : W, x w = 1 := by
    change ∑ w : W, (if w ∈ s then (s.card : ℝ)⁻¹ else 0) = 1
    simp [Finset.sum_ite, hs0]
  refine ⟨x, ⟨?_, hsum⟩, s, hs, fun w hw => ?_⟩
  · intro w
    dsimp [x]
    split <;> positivity
  · by_contra h
    exact hw (if_neg h)

private lemma mem_faceCenter {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {s : Finset W} (hs : s ∈ K.faces) {w : W} :
    (faceCenter K hs).val w ≠ 0 ↔ w ∈ s := by
  classical
  have hs0 : s.card ≠ 0 := Finset.card_ne_zero.mpr (K.isRelLowerSet_faces hs).1
  change (ite _ _ _) ≠ 0 ↔ _
  simp [hs0]

private lemma realization_isClosed {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    IsClosed {x : W → ℝ | x ∈ stdSimplex ℝ W ∧
      ∃ s ∈ K.faces, ∀ w, x w ≠ 0 → w ∈ s} := by
  let F : Finset W → Set (W → ℝ) := fun s => ⋂ w ∈ {w | w ∉ s}, {x | x w = 0}
  have hF (s : Finset W) : IsClosed (F s) := by
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply w) continuous_const
  have heq : {x : W → ℝ | x ∈ stdSimplex ℝ W ∧
      ∃ s ∈ K.faces, ∀ w, x w ≠ 0 → w ∈ s} =
      stdSimplex ℝ W ∩ ⋃ s ∈ K.faces, F s := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, F]
    constructor
    · rintro ⟨hx, s, hs, h⟩
      exact ⟨hx, s, hs, fun w hw => by by_contra hn; exact hw (h w hn)⟩
    · rintro ⟨hx, s, hs, h⟩
      exact ⟨hx, s, hs, fun w hw => by by_contra hn; exact hw (h w hn)⟩
  rw [heq]
  exact (isClosed_stdSimplex ℝ W).inter
    ((Set.toFinite K.faces).isClosed_biUnion fun s _ => hF s)

private lemma realization_isCompact {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    IsCompact {x : W → ℝ | x ∈ stdSimplex ℝ W ∧
      ∃ s ∈ K.faces, ∀ w, x w ≠ 0 → w ∈ s} :=
  (isCompact_stdSimplex ℝ W).of_isClosed_subset (realization_isClosed K) fun _ h => h.1

private noncomputable def coordinateMap {W : Type} [Fintype W] {V : Type u}
    (f : W → V) (x : W → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w => f w = v), x w

private lemma coordinateMap_continuous {W : Type} [Fintype W] {V : Type u}
    (f : W → V) : Continuous (coordinateMap f) := by
  classical
  exact continuous_pi fun v =>
    continuous_finset_sum (Finset.univ.filter (fun w => f w = v)) fun w _ =>
      continuous_apply w

private lemma coordinateMap_ne_zero {W : Type} [Fintype W] {V : Type u}
    {f : W → V} {x : W → ℝ} (hx : ∀ w, 0 ≤ x w) {v : V} :
    coordinateMap f x v ≠ 0 ↔ ∃ w, f w = v ∧ x w ≠ 0 := by
  classical
  change (∑ w ∈ Finset.univ.filter (fun w => f w = v), x w) ≠ 0 ↔ _
  have he : (∑ w ∈ Finset.univ.filter (fun w => f w = v), x w) = 0 ↔
      ∀ w ∈ Finset.univ.filter (fun w => f w = v), x w = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hx w)
  constructor
  · intro h
    by_contra! hn
    exact h (he.mpr fun w hw => hn w (Finset.mem_filter.mp hw).2)
  · rintro ⟨w, hw, hn⟩ heq
    exact hn (he.mp heq w (by simp [hw]))

private lemma simplicial_of_stars {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (F : Realization P → Realization K) (g : W → A)
    (hstar : ∀ (x : Realization P) (w : W), x.val w ≠ 0 → (F x).val (g w) ≠ 0) :
    IsSimplicialMap P K.toPreAbstractSimplicialComplex g := by
  classical
  intro s hs
  let x := faceCenter P hs
  refine (K.isRelLowerSet_faces (support_mem_faces K (F x))).2 ?_ ?_
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    exact mem_coordSupport.mpr (hstar x w ((mem_faceCenter hs).mpr hw))
  · exact (P.isRelLowerSet_faces hs).1.image g




private noncomputable def realizeMap {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (f : W → A) (hf : IsSimplicialMap P K.toPreAbstractSimplicialComplex f)
    (x : Realization P) : Realization K := by
  classical
  refine ⟨coordinateMap f x.val, ⟨?_, ?_⟩, (coordSupport x.val).image f,
    hf _ (support_mem_faces P x), ?_⟩
  · intro a
    apply Finset.sum_nonneg
    exact fun w _ => x.property.1.1 w
  · exact (Finset.sum_fiberwise Finset.univ f x.val).trans x.property.1.2
  · intro a ha
    obtain ⟨w, hw, h⟩ := (coordinateMap_ne_zero x.property.1.1).mp ha
    exact Finset.mem_image.mpr ⟨w, mem_coordSupport.mpr h, hw⟩

private lemma realizeMap_continuous {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (f : W → A) (hf : IsSimplicialMap P K.toPreAbstractSimplicialComplex f) :
    Continuous (realizeMap f hf) :=
  ((coordinateMap_continuous f).comp continuous_subtype_val).subtype_mk _

private lemma exists_stable_labels {X A : Type} [MetricSpace X] [CompactSpace X] [Fintype A]
    {K : AbstractSimplicialComplex A} (F : X → Realization K) (hF : Continuous F) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ label : X → A,
      ∀ x y, dist x y < δ → (F y).val (label x) ≠ 0 := by
  classical
  let N : ℝ := Fintype.card A + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hlabel (x : X) : ∃ a, N⁻¹ ≤ (F x).val a := by
    by_contra! h
    have hs : 1 ≤ ∑ a : A, N⁻¹ := by
      rw [← (F x).property.1.2]
      exact Finset.sum_le_sum fun a _ => (h a).le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have he := mul_inv_cancel₀ (ne_of_gt hN)
    have hp := inv_pos.mpr hN
    dsimp [N] at he
    nlinarith
  choose label hlabel using hlabel
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp hF))
      N⁻¹ (inv_pos.mpr hN)
  refine ⟨δ, hδ, label, fun x y hxy hzero => ?_⟩
  have h := (dist_le_pi_dist (F x).val (F y).val (label x)).trans_lt (hnear hxy)
  rw [Real.dist_eq, hzero, sub_zero, abs_of_nonneg ((F x).property.1.1 _)] at h
  exact (not_lt_of_ge (hlabel x)) h



open scoped BigOperators

private noncomputable def coneBaseFace {W : Type} [Fintype W] (s : Finset (Option W)) :
    Finset W := by
  classical
  exact Finset.univ.filter (fun w => some w ∈ s)

@[simp] private lemma mem_coneBaseFace {W : Type} [Fintype W]
    {s : Finset (Option W)} {w : W} : w ∈ coneBaseFace s ↔ some w ∈ s := by
  classical
  simp [coneBaseFace]

private noncomputable def cone {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    AbstractSimplicialComplex (Option W) where
  faces := {s | s.Nonempty ∧ ((coneBaseFace s).Nonempty → coneBaseFace s ∈ K.faces)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t ht htne => ⟨htne, fun hbase => ?_⟩⟩
    have hsub : coneBaseFace t ⊆ coneBaseFace s :=
      fun w hw => mem_coneBaseFace.mpr (ht (mem_coneBaseFace.mp hw))
    exact (K.isRelLowerSet_faces (hs.2 (hbase.mono hsub))).2 hsub hbase
  singleton_mem := by
    classical
    intro w
    refine ⟨Finset.singleton_nonempty _, fun hb => ?_⟩
    cases w with
    | none =>
      obtain ⟨a, ha⟩ := hb
      simpa using (mem_coneBaseFace.mp ha)
    | some w =>
      have he : coneBaseFace {some w} = {w} := by ext a; simp
      rw [he]
      exact K.singleton_mem w

private def coneEmb (W : Type) : W ↪ Option W :=
  ⟨Option.some, fun _ _ h => Option.some.inj h⟩

@[simp] private lemma coneEmb_apply (W : Type) (w : W) : coneEmb W w = some w := rfl

private lemma cone_face {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {s : Finset W} (hs : s ∈ K.faces) : s.map (coneEmb W) ∈ (cone K).faces := by
  classical
  have he : coneBaseFace (s.map (coneEmb W)) = s := by
    ext w
    simp
  exact ⟨(K.isRelLowerSet_faces hs).1.map, fun _ => he.symm ▸ hs⟩

private noncomputable def coneApex {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Realization (cone K) := by
  classical
  refine ⟨fun w => if none = w then 1 else 0, ite_eq_mem_stdSimplex ℝ none, {none},
    (cone K).singleton_mem none, ?_⟩
  intro w hw
  by_contra h
  apply hw
  simp [show (none : Option W) ≠ w by simpa [eq_comm] using h]

private noncomputable def coneRadius {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (cone K)) : ℝ :=
  ∑ w : W, y.val (some w)

private lemma coneRadius_eq {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (cone K)) : coneRadius y = 1 - y.val none := by
  have he := y.property.1.2
  rw [Fintype.sum_option] at he
  exact eq_sub_of_add_eq' he

private lemma coneRadius_mem {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (cone K)) : coneRadius y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun w _ => y.property.1.1 _, by
    rw [coneRadius_eq]
    linarith [y.property.1.1 none]⟩

private lemma coneRadius_apex {W : Type} [Fintype W] {K : AbstractSimplicialComplex W} :
    coneRadius (coneApex K) = 0 := by
  rw [coneRadius_eq]
  simp [coneApex]

private lemma cone_eq_apex_of_radius_eq_zero {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {y : Realization (cone K)}
    (hy : coneRadius y = 0) : y = coneApex K := by
  classical
  apply Subtype.ext
  funext w
  cases w with
  | none =>
    rw [coneRadius_eq] at hy
    simpa [coneApex] using (sub_eq_zero.mp hy).symm
  | some w =>
    have hz : ∑ v : W, y.val (some v) = 0 := hy
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => y.property.1.1 (some v))).mp hz
    simpa [coneApex] using hall w (Finset.mem_univ w)

private noncomputable def conePoint {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (r : unitInterval) (x : Realization K) : Realization (cone K) := by
  classical
  let z : Option W → ℝ := fun w => w.elim (1 - r.val) (fun w => r.val * x.val w)
  have hsum : ∑ w, z w = 1 := by
    simp [Fintype.sum_option, z, ← Finset.mul_sum, x.property.1.2]
  refine ⟨z, ⟨?_, hsum⟩, ?_⟩
  · intro w
    cases w with
    | none => exact sub_nonneg.mpr r.property.2
    | some w => exact mul_nonneg r.property.1 (x.property.1.1 w)
  · obtain ⟨s, hs, hb⟩ := x.property.2
    let S := insert none (s.map (coneEmb W))
    have he : coneBaseFace S = s := by
      ext w
      simp [S]
    refine ⟨S, ⟨Finset.insert_nonempty .., fun _ => he.symm ▸ hs⟩, ?_⟩
    intro w hw
    cases w with
    | none => simp [S]
    | some w =>
      have hxw : x.val w ≠ 0 := by
        intro hzero
        apply hw
        change r.val * x.val w = 0
        rw [hzero, mul_zero]
      simpa [S] using hb w hxw

private lemma coneRadius_point {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (r : unitInterval) (x : Realization K) : coneRadius (conePoint r x) = r.val := by
  rw [coneRadius_eq]
  change 1 - (1 - r.val) = r.val
  ring

private noncomputable def coneDirection {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (cone K))
    (hy : coneRadius y ≠ 0) : Realization K := by
  classical
  refine ⟨fun w => y.val (some w) / coneRadius y, ⟨?_, ?_⟩, ?_⟩
  · intro w
    exact div_nonneg (y.property.1.1 _) (coneRadius_mem y).1
  · rw [← Finset.sum_div]
    change coneRadius y / coneRadius y = 1
    exact div_self hy
  · obtain ⟨s, hs, hsub⟩ := y.property.2
    have hnonzero : ∃ w : W, y.val (some w) ≠ 0 := by
      by_contra! hz
      exact hy (by simp [coneRadius, hz])
    obtain ⟨w, hw⟩ := hnonzero
    refine ⟨coneBaseFace s, hs.2 ⟨w, mem_coneBaseFace.mpr (hsub _ hw)⟩, ?_⟩
    intro v hv
    apply mem_coneBaseFace.mpr
    apply hsub
    intro hz
    exact hv (by simp [hz])

private lemma conePoint_direction {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (cone K)) (hy : coneRadius y ≠ 0) :
    conePoint ⟨coneRadius y, coneRadius_mem y⟩ (coneDirection y hy) = y := by
  apply Subtype.ext
  funext w
  cases w with
  | none =>
    change 1 - coneRadius y = y.val none
    rw [coneRadius_eq]
    ring
  | some w =>
    change coneRadius y * (y.val (some w) / coneRadius y) = y.val (some w)
    field_simp

private lemma coneDirection_point {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (r : unitInterval) (x : Realization K)
    (h : coneRadius (conePoint r x) ≠ 0) : coneDirection (conePoint r x) h = x := by
  apply Subtype.ext
  funext w
  change r.val * x.val w / coneRadius (conePoint r x) = x.val w
  rw [coneRadius_point] at h ⊢
  field_simp

private lemma conePoint_continuous {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} :
    Continuous (fun p : unitInterval × Realization K => conePoint p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  cases w with
  | none => exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  | some w =>
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply w).comp (continuous_subtype_val.comp continuous_snd))




private lemma sphere_norm {n : ℕ}
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖z.val‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using z.property

private noncomputable def coneForward {n : ℕ} (T : SphereTriangulation n)
    (y : Realization (cone T.complex)) : EuclideanSpace ℝ (Fin n) :=
  if h : coneRadius y = 0 then 0 else
    coneRadius y • (T.homeo (coneDirection y h)).val

private lemma coneForward_norm {n : ℕ} (T : SphereTriangulation n)
    (y : Realization (cone T.complex)) : ‖coneForward T y‖ = coneRadius y := by
  unfold coneForward
  split
  · simp_all
  · rw [norm_smul, sphere_norm, Real.norm_eq_abs, abs_of_nonneg (coneRadius_mem y).1, mul_one]

private lemma coneForward_point {n : ℕ} (T : SphereTriangulation n)
    (r : unitInterval) (x : Realization T.complex) :
    coneForward T (conePoint r x) = r.val • (T.homeo x).val := by
  unfold coneForward
  split
  · rw [coneRadius_point] at *
    simp_all
  · rename_i h
    rw [coneDirection_point r x h, coneRadius_point]

private lemma coneForward_continuous {n : ℕ} (T : SphereTriangulation n) :
    Continuous (coneForward T) := by
  classical
  by_cases h : Nonempty (Realization T.complex)
  · letI : CompactSpace (Realization T.complex) :=
      isCompact_iff_compactSpace.mp (realization_isCompact T.complex)
    have hsurj : Function.Surjective
        (fun p : unitInterval × Realization T.complex => conePoint p.1 p.2) := by
      intro y
      by_cases hz : coneRadius y = 0
      · refine ⟨(0, Classical.choice h), ?_⟩
        exact (cone_eq_apex_of_radius_eq_zero (by simp [coneRadius_point])).trans
          (cone_eq_apex_of_radius_eq_zero hz).symm
      · exact ⟨(⟨coneRadius y, coneRadius_mem y⟩, coneDirection y hz),
          conePoint_direction y hz⟩
    have hquo := Topology.IsQuotientMap.of_surjective_continuous hsurj conePoint_continuous
    apply hquo.continuous_iff.mpr
    change Continuous (fun p : unitInterval × Realization T.complex =>
      coneForward T (conePoint p.1 p.2))
    simp only [coneForward_point]
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (T.homeo.continuous.comp continuous_snd))
  · convert (continuous_const : Continuous
      (fun _ : Realization (cone T.complex) => (0 : EuclideanSpace ℝ (Fin n)))) using 1
    funext y
    have hy : coneRadius y = 0 := by
      by_contra hn
      exact h ⟨coneDirection y hn⟩
    simp [coneForward, hy]

private lemma coneForward_injective {n : ℕ} (T : SphereTriangulation n) :
    Function.Injective (coneForward T) := by
  intro x y h
  have hr := congrArg norm h
  simp only [coneForward_norm] at hr
  by_cases hx : coneRadius x = 0
  · exact (cone_eq_apex_of_radius_eq_zero hx).trans
      (cone_eq_apex_of_radius_eq_zero (hr.symm.trans hx)).symm
  · have hy : coneRadius y ≠ 0 := fun hc => hx (hr.trans hc)
    have hdir : coneDirection x hx = coneDirection y hy := by
      apply T.homeo.injective
      apply Subtype.ext
      simp only [coneForward, dif_neg hx, dif_neg hy] at h
      rw [← hr] at h
      have hinv := congrArg (fun z : EuclideanSpace ℝ (Fin n) => (coneRadius x)⁻¹ • z) h
      simpa [smul_smul, inv_mul_cancel₀ hx] using hinv
    rw [← conePoint_direction x hx, ← conePoint_direction y hy, hdir]
    exact congrArg (fun r => conePoint r (coneDirection y hy)) (Subtype.ext hr)

private noncomputable def coneToBall {n : ℕ} (T : SphereTriangulation n)
    (y : Realization (cone T.complex)) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨coneForward T y, by simpa [Metric.mem_closedBall, dist_zero_right, coneForward_norm]
    using (coneRadius_mem y).2⟩

private lemma coneToBall_surjective {n : ℕ} (T : SphereTriangulation n) :
    Function.Surjective (coneToBall T) := by
  intro z
  by_cases hz : z.val = 0
  · refine ⟨coneApex T.complex, Subtype.ext ?_⟩
    simp [coneToBall, coneForward, coneRadius_apex, hz]
  · let r : unitInterval := ⟨‖z.val‖, norm_nonneg _, by
      rw [← dist_zero_right]
      exact z.property⟩
    have hr : r.val ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨r.val⁻¹ • z.val, by
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, r,
          abs_of_nonneg (norm_nonneg z.val), hr, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
    refine ⟨conePoint r (T.homeo.symm v), Subtype.ext ?_⟩
    change coneForward T _ = _
    rw [coneForward_point, T.homeo.apply_symm_apply]
    change r.val • (r.val⁻¹ • z.val) = z.val
    simp [smul_smul, mul_inv_cancel₀ hr]

private noncomputable def coneHomeo {n : ℕ} (T : SphereTriangulation n) :
    Realization (cone T.complex) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  letI : CompactSpace (Realization (cone T.complex)) :=
    isCompact_iff_compactSpace.mp (realization_isCompact (cone T.complex))
  let e := Equiv.ofBijective (coneToBall T)
    ⟨fun x y h => coneForward_injective T (congrArg Subtype.val h), coneToBall_surjective T⟩
  exact (show Continuous e from (coneForward_continuous T).subtype_mk _).homeoOfEquivCompactToT2

private lemma coneHomeo_boundary {n : ℕ} (T : SphereTriangulation n)
    (x : Realization T.complex) (y : Realization (cone T.complex)) :
    (coneHomeo T y).val = (T.homeo x).val ↔
      (∀ v, y.val (coneEmb T.Vertex v) = x.val v) ∧
      (∀ w ∉ Set.range (coneEmb T.Vertex), y.val w = 0) := by
  change coneForward T y = (T.homeo x).val ↔ _
  have he : coneForward T (conePoint 1 x) = (T.homeo x).val := by
    rw [coneForward_point]
    exact one_smul ℝ _
  rw [← he, (coneForward_injective T).eq_iff]
  constructor
  · rintro rfl
    constructor
    · intro w
      change (1 : ℝ) * x.val w = x.val w
      simp
    · intro w hw
      cases w with
      | none => change 1 - (1 : ℝ) = 0; ring
      | some w => exact (hw ⟨w, rfl⟩).elim
  · rintro ⟨ha, hb⟩
    apply Subtype.ext
    funext w
    cases w with
    | none =>
      have hh := hb none (by rintro ⟨v, hv⟩; cases hv)
      change y.val none = 1 - (1 : ℝ)
      simpa using hh
    | some w =>
      change y.val (some w) = (1 : ℝ) * x.val w
      simpa using ha w





private def Carries {V : Type u} (C : PreAbstractSimplicialComplex V) (x : V → ℝ) : Prop :=
  ∃ s ∈ C.faces, ∀ v, x v ≠ 0 ↔ v ∈ s

private lemma carries_sup {V : Type u} {C D : PreAbstractSimplicialComplex V} {x : V → ℝ} :
    Carries (C ⊔ D) x ↔ Carries C x ∨ Carries D x := by
  constructor
  · rintro ⟨s, hs, he⟩
    change s ∈ C.faces ∨ s ∈ D.faces at hs
    exact hs.imp (fun hc => ⟨s, hc, he⟩) (fun hd => ⟨s, hd, he⟩)
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ⟨s, Or.inl hs, he⟩
    · exact ⟨s, Or.inr hs, he⟩

private lemma carries_inf {V : Type u} {C D : PreAbstractSimplicialComplex V} {x : V → ℝ} :
    Carries (C ⊓ D) x ↔ Carries C x ∧ Carries D x := by
  constructor
  · rintro ⟨s, ⟨hc, hd⟩, he⟩
    exact ⟨⟨s, hc, he⟩, ⟨s, hd, he⟩⟩
  · rintro ⟨⟨s, hs, hxs⟩, t, ht, hxt⟩
    have h : s = t := Finset.ext fun v => (hxs v).symm.trans (hxt v)
    exact ⟨s, ⟨hs, h.symm ▸ ht⟩, hxs⟩

private lemma carries_coordinateMap {W : Type} [Fintype W] {V : Type u}
    {K : AbstractSimplicialComplex W} {C : PreAbstractSimplicialComplex V}
    {f : W → V} (hf : IsSimplicialMap K C f) (x : Realization K) :
    Carries C (coordinateMap f x.val) := by
  classical
  refine ⟨(coordSupport x.val).image f, hf _ (support_mem_faces K x), ?_⟩
  intro v
  rw [coordinateMap_ne_zero x.property.1.1, Finset.mem_image]
  simp only [mem_coordSupport, and_comm]

private lemma coordinateMap_on_boundary {W A : Type} [Fintype W] [Fintype A]
    {V : Type u} (j : W ↪ A) {f : W → V} {g : A → V}
    {x : W → ℝ} {y : A → ℝ} (hg : ∀ w, g (j w) = f w)
    (hy : ∀ w, y (j w) = x w) (hz : ∀ a ∉ Set.range j, y a = 0) :
    coordinateMap g y = coordinateMap f x := by
  classical
  funext v
  simp only [coordinateMap, Finset.sum_filter]
  let F : A → ℝ := fun a => if g a = v then y a else 0
  change ∑ a, F a = _
  have hsum : ∑ a ∈ Finset.univ.map j, F a = ∑ a, F a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a ha hna
    have hn : a ∉ Set.range j := by
      rintro ⟨w, rfl⟩
      exact hna (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩)
    simp [F, hz a hn]
  rw [← hsum, Finset.sum_map]
  simp only [F, hg, hy]

private def ContinuousBallExtension {n : ℕ} {V : Type u}
    (T : SphereTriangulation n) (C : PreAbstractSimplicialComplex V) (f : T.Vertex → V) : Prop :=
  ∃ F : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → (V → ℝ),
    Continuous F ∧ (∀ y, Carries C (F y)) ∧ (∀ y v, 0 ≤ F y v) ∧
    (∃ A : Finset V, ∀ y v, v ∉ A → F y v = 0) ∧
    (∀ x : Realization T.complex,
      F ⟨(T.homeo x).val, (Metric.sphere_subset_closedBall (T.homeo x).property)⟩ =
        coordinateMap f x.val)

private lemma continuousBallExtension_of_hasBallExtension {n : ℕ} {V : Type u}
    {T : SphereTriangulation n} {C : PreAbstractSimplicialComplex V} {f : T.Vertex → V}
    (h : HasBallExtension T C f) : ContinuousBallExtension T C f := by
  classical
  obtain ⟨W, hW, B, j, e, g, hj, he, hB, hg⟩ := h
  letI := hW
  let F := fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
    coordinateMap g (e.symm y).val
  refine ⟨F, (coordinateMap_continuous g).comp (continuous_subtype_val.comp e.symm.continuous),
    fun y => carries_coordinateMap hB (e.symm y), ?_, ?_, ?_⟩
  · intro y v
    change 0 ≤ coordinateMap g (e.symm y).val v
    exact Finset.sum_nonneg fun w _ => (e.symm y).property.1.1 w
  · refine ⟨Finset.univ.image g, fun y v hv => ?_⟩
    by_contra hzero
    obtain ⟨w, hgw, _⟩ := (coordinateMap_ne_zero (e.symm y).property.1.1).mp hzero
    exact hv (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hgw⟩)
  · intro x
    let b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨(T.homeo x).val, Metric.sphere_subset_closedBall (T.homeo x).property⟩
    have hxy : (e (e.symm b)).val = (T.homeo x).val := by simp [b]
    obtain ⟨heq, hz⟩ := (he x (e.symm b)).mp hxy
    exact coordinateMap_on_boundary j hg heq hz

-- The barycentric subdivision is obtained by decomposing coordinates by level.


open scoped BigOperators

private abbrev FaceVertex {W : Type} (K : AbstractSimplicialComplex W) :=
  {s : Finset W // s ∈ K.faces}

private noncomputable instance {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Fintype (FaceVertex K) := Fintype.ofFinite _

private def NestedWeights {W : Type} {K : AbstractSimplicialComplex W}
    (q : FaceVertex K → ℝ) : Prop :=
  ∀ s t, q s ≠ 0 → q t ≠ 0 → s.val ⊆ t.val ∨ t.val ⊆ s.val

private noncomputable def layerSum {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (q : FaceVertex K → ℝ) (w : W) : ℝ := by
  classical
  exact ∑ s : FaceVertex K, if w ∈ s.val then q s else 0

private lemma layerSum_ne_zero {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {q : FaceVertex K → ℝ} (hq : ∀ s, 0 ≤ q s) {w : W} :
    layerSum q w ≠ 0 ↔ ∃ s : FaceVertex K, w ∈ s.val ∧ q s ≠ 0 := by
  classical
  simp only [layerSum, ← Finset.sum_filter]
  have he : (∑ s ∈ Finset.univ.filter (fun s : FaceVertex K => w ∈ s.val), q s) = 0 ↔
      ∀ s ∈ Finset.univ.filter (fun s : FaceVertex K => w ∈ s.val), q s = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hq s)
  constructor
  · intro h
    by_contra! hn
    exact h (he.mpr fun s hs => hn s (Finset.mem_filter.mp hs).2)
  · rintro ⟨s, hs, hnz⟩ h
    exact hnz (he.mp h s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))

open scoped Classical in
private lemma layerSum_add_face {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (q : FaceVertex K → ℝ) (s : FaceVertex K) (a : ℝ) (w : W) :
    layerSum (fun t => q t + if t = s then a else 0) w =
      layerSum q w + if w ∈ s.val then a else 0 := by
  classical
  unfold layerSum
  calc
    _ = ∑ t : FaceVertex K, ((if w ∈ t.val then q t else 0) +
        (if t = s then (if w ∈ s.val then a else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t = s
      · subst t
        by_cases hw : w ∈ s.val <;> simp [hw]
      · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private lemma exists_nestedWeights {W : Type} [Fintype W] (K : AbstractSimplicialComplex W)
    (x : W → ℝ) (hx : ∀ w, 0 ≤ x w) (hs : coordSupport x ∈ K.faces ∨ coordSupport x = ∅) :
    ∃ q : FaceVertex K → ℝ, (∀ s, 0 ≤ q s) ∧ NestedWeights q ∧ layerSum q = x := by
  classical
  let P (n : ℕ) := ∀ (y : W → ℝ), (∀ w, 0 ≤ y w) →
    (coordSupport y ∈ K.faces ∨ coordSupport y = ∅) → (coordSupport y).card = n →
    ∃ q : FaceVertex K → ℝ, (∀ s, 0 ≤ q s) ∧ NestedWeights q ∧ layerSum q = y
  have hall (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy hys hn
      rcases hys with hys | hz
      · let S := coordSupport y
        have hS : S.Nonempty := (K.isRelLowerSet_faces hys).1
        obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S y hS
        let z : W → ℝ := fun v => if v ∈ S then y v - y w else 0
        have hz_nonneg (v : W) : 0 ≤ z v := by
          by_cases hv : v ∈ S
          · rw [show z v = y v - y w from if_pos hv]
            exact sub_nonneg.mpr (hmin v hv)
          · simp [z, hv]
        have hz_sub : coordSupport z ⊆ S := by
          intro v hv
          by_contra hnmem
          exact mem_coordSupport.mp hv (by simp [z, hnmem])
        have hz_lt : (coordSupport z).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hz_sub, fun heq => ?_⟩
          have hmem : w ∈ coordSupport z := heq.symm ▸ hw
          exact mem_coordSupport.mp hmem (by simp [z, hw])
        have hz_face : coordSupport z ∈ K.faces ∨ coordSupport z = ∅ := by
          rcases (coordSupport z).eq_empty_or_nonempty with h | h
          · exact Or.inr h
          · exact Or.inl ((K.isRelLowerSet_faces hys).2 hz_sub h)
        obtain ⟨q, hq, hchain, hsum⟩ :=
          ih _ hz_lt z hz_nonneg hz_face rfl
        let s : FaceVertex K := ⟨S, hys⟩
        have hin (t : FaceVertex K) (ht : q t ≠ 0) : t.val ⊆ S := by
          intro v hv
          apply hz_sub
          apply mem_coordSupport.mpr
          rw [← hsum]
          exact (layerSum_ne_zero hq).mpr ⟨t, hv, ht⟩
        let p : FaceVertex K → ℝ := fun t => q t + if t = s then y w else 0
        refine ⟨p, fun t => add_nonneg (hq t) (by split <;> simp_all), ?_, ?_⟩
        · intro a b ha hb
          by_cases ha' : a = s
          · subst a
            by_cases hb' : b = s
            · subst b
              exact Or.inl Finset.Subset.rfl
            · exact Or.inr (hin b (by simpa [p, hb'] using hb))
          · by_cases hb' : b = s
            · subst b
              exact Or.inl (hin a (by simpa [p, ha'] using ha))
            · exact hchain a b (by simpa [p, ha'] using ha) (by simpa [p, hb'] using hb)
        · funext v
          change layerSum (fun t => q t + if t = s then y w else 0) v = y v
          rw [layerSum_add_face, hsum]
          change z v + (if v ∈ S then y w else 0) = y v
          by_cases hv : v ∈ S
          · simp [z, hv]
          · have he : y v = 0 := by
              by_contra hne
              exact hv (mem_coordSupport.mpr hne)
            simp [z, hv, he]
      · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
        · intro s t h
          exact (h rfl).elim
        · change layerSum (K := K) (fun _ => (0 : ℝ)) = y
          funext v
          have hzero : y v = 0 := by
            by_contra hn
            have hm := mem_coordSupport.mpr hn
            rw [hz] at hm
            exact Finset.notMem_empty _ hm
          simp [layerSum, hzero]
  exact hall _ x hx hs rfl

-- Strict coordinate cuts identify the active faces of a nested decomposition.


open scoped BigOperators

private lemma exists_max_nested_face {W : Type} {K : AbstractSimplicialComplex W}
    {S : Finset (FaceVertex K)} (hne : S.Nonempty)
    (hchain : ∀ s ∈ S, ∀ t ∈ S, s.val ⊆ t.val ∨ t.val ⊆ s.val) :
    ∃ s ∈ S, ∀ t ∈ S, t.val ⊆ s.val := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S (fun a => a.val.card) hne
  refine ⟨s, hs, fun t ht => ?_⟩
  rcases hchain t ht s hs with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h (hmax t ht)]

private lemma layerSum_strict_of_sep {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {q : FaceVertex K → ℝ} (hq : ∀ s, 0 ≤ q s) (hchain : NestedWeights q)
    {s : FaceVertex K} (hs : q s ≠ 0) {a b : W} (ha : a ∈ s.val) (hb : b ∉ s.val) :
    layerSum q b < layerSum q a := by
  classical
  unfold layerSum
  apply Finset.sum_lt_sum
  · intro t _
    by_cases hqt : q t = 0
    · simp [hqt]
    by_cases hbt : b ∈ t.val
    · have hat : a ∈ t.val := by
        rcases hchain s t hs hqt with h | h
        · exact h ha
        · exact (hb (h hbt)).elim
      simp [hbt, hat]
    · simp only [if_neg hbt]
      split <;> simp [hq]
  · exact ⟨s, Finset.mem_univ _, by
      simpa [ha, hb] using lt_of_le_of_ne (hq s) (Ne.symm hs)⟩

private lemma layerSum_zero_of_nested {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {q : FaceVertex K → ℝ} (hchain : NestedWeights q) (hz : ∀ w, layerSum q w = 0) :
    q = fun _ => 0 := by
  classical
  funext t
  by_contra ht
  let S : Finset (FaceVertex K) := Finset.univ.filter (fun s => q s ≠ 0)
  have hsne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hs_chain : ∀ s ∈ S, ∀ v ∈ S, s.val ⊆ v.val ∨ v.val ⊆ s.val := by
    intro a ha b hb
    exact hchain a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨s, hs, hmax⟩ := exists_max_nested_face hsne hs_chain
  have hs_ne : q s ≠ 0 := (Finset.mem_filter.mp hs).2
  have hex : ∃ w ∈ s.val, ∀ a ∈ S, a ≠ s → w ∉ a.val := by
    rcases (S.erase s).eq_empty_or_nonempty with h | h
    · obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces s.property).1
      refine ⟨w, hw, fun a ha hne => ?_⟩
      have he := Finset.mem_erase.mpr ⟨hne, ha⟩
      rw [h] at he
      exact (Finset.notMem_empty _ he).elim
    · obtain ⟨v, hv, hvm⟩ := exists_max_nested_face h (by
        intro a ha b hb
        exact hs_chain a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      have hvs := hmax v (Finset.mem_of_mem_erase hv)
      have hnot : ¬ s.val ⊆ v.val := by
        intro hh
        exact (Finset.mem_erase.mp hv).1 (Subtype.ext (Finset.Subset.antisymm hvs hh))
      obtain ⟨w, hw, hwn⟩ := Finset.not_subset.mp hnot
      exact ⟨w, hw, fun a ha hne hwa => hwn (hvm a (Finset.mem_erase.mpr ⟨hne, ha⟩) hwa)⟩
  obtain ⟨w, hw, hother⟩ := hex
  have he : layerSum q w = q s := by
    unfold layerSum
    rw [Finset.sum_eq_single s]
    · simp [hw]
    · intro a _ hne
      by_cases ha : q a = 0
      · simp [ha]
      · simp [hother a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) hne]
    · simp
  exact hs_ne (he.symm.trans (hz w))

private lemma layerSum_injective_on_nonnegative_nested
    {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {p q : FaceVertex K → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hpc : NestedWeights p) (hqc : NestedWeights q) (he : layerSum p = layerSum q) :
    p = q := by
  classical
  have hcross {s t : FaceVertex K} (hs : p s ≠ 0) (ht : q t ≠ 0) :
      s.val ⊆ t.val ∨ t.val ⊆ s.val := by
    by_contra! h
    obtain ⟨a, ha, han⟩ := Finset.not_subset.mp h.1
    obtain ⟨b, hb, hbn⟩ := Finset.not_subset.mp h.2
    have h₁ := layerSum_strict_of_sep hp hpc hs ha hbn
    have h₂ := layerSum_strict_of_sep hq hqc ht hb han
    rw [he] at h₁
    exact (not_lt_of_ge h₂.le) h₁
  let r : FaceVertex K → ℝ := fun a => p a - q a
  have hchain : NestedWeights r := by
    have hsplit (a : FaceVertex K) (ha : r a ≠ 0) : p a ≠ 0 ∨ q a ≠ 0 := by
      by_contra! hz
      exact ha (by simp [r, hz.1, hz.2])
    intro a b ha hb
    rcases hsplit a ha with hpa | hqa <;> rcases hsplit b hb with hpb | hqb
    · exact hpc a b hpa hpb
    · exact hcross hpa hqb
    · exact (hcross hpb hqa).symm
    · exact hqc a b hqa hqb
  have hz (w : W) : layerSum r w = 0 := by
    have h : layerSum r w = layerSum p w - layerSum q w := by
      unfold layerSum
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : w ∈ a.val <;> simp [ha, r]
    rw [h, he, sub_self]
  have hr := layerSum_zero_of_nested hchain hz
  exact funext fun a => sub_eq_zero.mp (congrFun hr a)

-- The subdivision map sends each new vertex to the center of its face.


open scoped BigOperators

private noncomputable def subdivision {W : Type} (K : AbstractSimplicialComplex W) :
    AbstractSimplicialComplex (FaceVertex K) where
  faces := {S | S.Nonempty ∧ ∀ s ∈ S, ∀ t ∈ S, s.val ⊆ t.val ∨ t.val ⊆ s.val}
  isRelLowerSet_faces := by
    intro S h
    exact ⟨h.1, fun _ hsub hne => ⟨hne, fun s hs t ht => h.2 s (hsub hs) t (hsub ht)⟩⟩
  singleton_mem := by
    intro s
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact Or.inl Finset.Subset.rfl

private lemma faceCard_pos {W : Type} {K : AbstractSimplicialComplex W} (s : FaceVertex K) :
    0 < (s.val.card : ℝ) := by
  exact_mod_cast (K.isRelLowerSet_faces s.property).1.card_pos

private lemma layerSum_total {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (q : FaceVertex K → ℝ) :
    ∑ w : W, layerSum q w = ∑ s : FaceVertex K, (s.val.card : ℝ) * q s := by
  classical
  unfold layerSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [Finset.sum_ite]

private noncomputable def subdivisionWeights {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (subdivision K)) :
    FaceVertex K → ℝ := fun s => y.val s / s.val.card

private lemma subdivisionWeights_nonneg {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (subdivision K)) (s : FaceVertex K) :
    0 ≤ subdivisionWeights y s :=
  div_nonneg (y.property.1.1 s) (faceCard_pos s).le

private lemma subdivisionWeights_nested {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (subdivision K)) :
    NestedWeights (subdivisionWeights y) := by
  intro s t hs ht
  have h := support_mem_faces (subdivision K) y
  exact h.2 s (mem_coordSupport.mpr fun h => hs (by simp [subdivisionWeights, h]))
    t (mem_coordSupport.mpr fun h => ht (by simp [subdivisionWeights, h]))

private noncomputable def subdivisionMap {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (subdivision K)) : Realization K := by
  classical
  let q := subdivisionWeights y
  refine ⟨layerSum q, ⟨?_, ?_⟩, ?_⟩
  · intro w
    unfold layerSum
    exact Finset.sum_nonneg fun s _ => by split <;> simp [q, subdivisionWeights_nonneg]
  · rw [layerSum_total, ← y.property.1.2]
    apply Finset.sum_congr rfl
    intro s _
    have hn : (s.val.card : ℝ) ≠ 0 := (faceCard_pos s).ne'
    change (s.val.card : ℝ) * (y.val s / s.val.card) = y.val s
    field_simp
  · let S := coordSupport y.val
    have hS : S ∈ (subdivision K).faces := support_mem_faces _ y
    obtain ⟨s, hs, hmax⟩ := exists_max_nested_face hS.1 hS.2
    refine ⟨s.val, s.property, fun w hw => ?_⟩
    obtain ⟨t, ht, hq⟩ := (layerSum_ne_zero (subdivisionWeights_nonneg y)).mp hw
    exact hmax t (mem_coordSupport.mpr fun h => hq (by simp [subdivisionWeights, h])) ht

private lemma subdivisionMap_continuous {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Continuous (@subdivisionMap W _ K) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  apply continuous_finset_sum
  intro s _
  by_cases h : w ∈ s.val
  · simp only [if_pos h, subdivisionWeights]
    exact ((continuous_apply s).comp continuous_subtype_val).div_const _
  · simp only [if_neg h]
    exact continuous_const

private lemma subdivisionMap_injective {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Function.Injective (@subdivisionMap W _ K) := by
  intro x y h
  have he := layerSum_injective_on_nonnegative_nested
    (subdivisionWeights_nonneg x) (subdivisionWeights_nonneg y)
    (subdivisionWeights_nested x) (subdivisionWeights_nested y) (congrArg Subtype.val h)
  apply Subtype.ext
  funext s
  have hh : x.val s / s.val.card = y.val s / s.val.card := congrFun he s
  have hn : (s.val.card : ℝ) ≠ 0 := (faceCard_pos s).ne'
  exact (div_left_inj' hn).mp hh

private lemma subdivisionMap_surjective {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Function.Surjective (@subdivisionMap W _ K) := by
  classical
  intro x
  obtain ⟨q, hq, hchain, hsum⟩ := exists_nestedWeights K x.val x.property.1.1
    (Or.inl (support_mem_faces K x))
  let z : FaceVertex K → ℝ := fun s => (s.val.card : ℝ) * q s
  have hz : z ∈ stdSimplex ℝ (FaceVertex K) := by
    refine ⟨fun s => mul_nonneg (faceCard_pos s).le (hq s), ?_⟩
    change (∑ s : FaceVertex K, (s.val.card : ℝ) * q s) = 1
    rw [← layerSum_total, hsum]
    exact x.property.1.2
  have hface : coordSupport z ∈ (subdivision K).faces := by
    obtain ⟨s, hs⟩ := support_nonempty hz
    refine ⟨⟨s, mem_coordSupport.mpr hs⟩, fun a ha b hb => ?_⟩
    have hq' (t : FaceVertex K) (ht : t ∈ coordSupport z) : q t ≠ 0 := by
      intro hzero
      exact mem_coordSupport.mp ht (by simp [z, hzero])
    exact hchain a b (hq' a ha) (hq' b hb)
  let y : Realization (subdivision K) := ⟨z, hz, coordSupport z, hface,
    fun _ h => mem_coordSupport.mpr h⟩
  have he : subdivisionWeights y = q := by
    funext s
    have hn : (s.val.card : ℝ) ≠ 0 := (faceCard_pos s).ne'
    change (s.val.card : ℝ) * q s / s.val.card = q s
    field_simp
  refine ⟨y, Subtype.ext ?_⟩
  change layerSum (subdivisionWeights y) = x.val
  rw [he, hsum]

private noncomputable def subdivisionHomeo {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) : Realization (subdivision K) ≃ₜ Realization K := by
  letI : CompactSpace (Realization (subdivision K)) :=
    isCompact_iff_compactSpace.mp (realization_isCompact (subdivision K))
  let e := Equiv.ofBijective (@subdivisionMap W _ K)
    ⟨subdivisionMap_injective K, subdivisionMap_surjective K⟩
  exact (show Continuous e from subdivisionMap_continuous K).homeoOfEquivCompactToT2

-- Clipping the coordinates splits a point into its outer and inner contributions.


open scoped BigOperators

private lemma exists_clip_mass {W : Type} [Fintype W] (x : W → ℝ)
    (hx : ∀ w, 0 ≤ x w) (r : ℝ) (hr : r ∈ Set.Icc 0 (∑ w, x w)) :
    ∃ t : ℝ, 0 ≤ t ∧ (∑ w, min (x w) t) = r := by
  classical
  let M := ∑ w, x w
  let F : ℝ → ℝ := fun t => ∑ w, min (x w) t
  have hc : Continuous F := continuous_finset_sum _ fun w _ => continuous_const.min continuous_id
  have hzero : F 0 = 0 := by simp [F, min_eq_right (hx _), hx]
  have hM : F M = M := by
    apply Finset.sum_congr rfl
    intro w hw
    exact min_eq_left (Finset.single_le_sum (fun v _ => hx v) hw)
  have hmem : r ∈ Set.Icc (F 0) (F M) := by simpa only [hzero, hM] using hr
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (show 0 ≤ M from Finset.sum_nonneg
    (fun w _ => hx w)) hc.continuousOn hmem
  exact ⟨t, ht.1, htr⟩

private lemma clip_eq_of_mass_eq {W : Type} [Fintype W] (x : W → ℝ)
    {a b : ℝ} (he : ∑ w, min (x w) a = ∑ w, min (x w) b) :
    (fun w => min (x w) a) = fun w => min (x w) b := by
  have hdir {p q : ℝ} (hpq : p ≤ q)
      (heq : ∑ w, min (x w) p = ∑ w, min (x w) q) :
      (fun w => min (x w) p) = fun w => min (x w) q := by
    funext w
    exact (Finset.sum_eq_sum_iff_of_le (fun v _ => min_le_min_left (x v) hpq)).1 heq
      w (Finset.mem_univ w)
  rcases le_total a b with hab | hba
  · exact hdir hab he
  · exact (hdir hba he.symm).symm

private lemma exists_collar_weights {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) (x : Realization K)
    (r : unitInterval) :
    ∃ (p : W → ℝ) (q : FaceVertex K → ℝ),
      (∀ w, 0 ≤ p w) ∧ (∀ s, 0 ≤ q s) ∧ NestedWeights q ∧
      (∀ w, p w + layerSum q w = x.val w) ∧
      (∑ w, layerSum q w) = r.val ∧
      (∀ w, p w ≠ 0 → ∀ s, q s ≠ 0 → w ∈ s.val) := by
  classical
  obtain ⟨t, ht, hmass⟩ := exists_clip_mass x.val x.property.1.1 r.val
    (by simpa only [x.property.1.2] using r.property)
  let z : W → ℝ := fun w => min (x.val w) t
  have hz_nonneg (w : W) : 0 ≤ z w := le_min (x.property.1.1 w) ht
  have hzs : coordSupport z ⊆ coordSupport x.val := by
    intro w hw
    apply mem_coordSupport.mpr
    intro hx
    exact mem_coordSupport.mp hw (by simp [z, hx, min_eq_left ht])
  have hzf : coordSupport z ∈ K.faces ∨ coordSupport z = ∅ := by
    rcases (coordSupport z).eq_empty_or_nonempty with h | h
    · exact Or.inr h
    · exact Or.inl ((K.isRelLowerSet_faces (support_mem_faces K x)).2 hzs h)
  obtain ⟨q, hq, hc, he⟩ := exists_nestedWeights K z hz_nonneg hzf
  refine ⟨fun w => x.val w - z w, q, fun w => sub_nonneg.mpr (min_le_left _ _),
    hq, hc, ?_, he.symm ▸ hmass, ?_⟩
  · intro w
    rw [he]
    ring
  · intro w hw s hs
    by_contra hn
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces s.property).1
    have hlt := layerSum_strict_of_sep hq hc hs hv hn
    rw [he] at hlt
    have htw : t < x.val w := by
      by_contra! h
      exact hw (by simp [z, min_eq_left h])
    have hw' : z w = t := min_eq_right htw.le
    rw [hw'] at hlt
    exact (not_lt_of_ge (min_le_right (x.val v) t)) hlt

private lemma collar_layers_are_clipped {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {p : W → ℝ} {q : FaceVertex K → ℝ}
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ s, 0 ≤ q s)
    (hc : ∀ w, p w ≠ 0 → ∀ s, q s ≠ 0 → w ∈ s.val)
    (w : W) :
    layerSum q w = min (p w + layerSum q w) (∑ s, q s) := by
  classical
  by_cases hw : p w = 0
  · rw [hw, zero_add, min_eq_left]
    unfold layerSum
    apply Finset.sum_le_sum
    intro s _
    split <;> simp [hq]
  · have hfull : layerSum q w = ∑ s, q s := by
      unfold layerSum
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : q s = 0
      · simp [hs]
      · simp [hc w hw s hs]
    rw [hfull, min_eq_right (by linarith [hp w])]

-- The collar triangulates the product of a finite realization with the interval.


open scoped BigOperators

private noncomputable def collarOuterFace {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (S : Finset (W ⊕ FaceVertex K)) : Finset W := by
  classical
  exact Finset.univ.filter (fun w => Sum.inl w ∈ S)

@[simp] private lemma mem_collarOuterFace {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {S : Finset (W ⊕ FaceVertex K)} {w : W} :
    w ∈ collarOuterFace S ↔ Sum.inl w ∈ S := by
  classical
  simp [collarOuterFace]

private noncomputable def collar {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    AbstractSimplicialComplex (W ⊕ FaceVertex K) where
  faces := {S | S.Nonempty ∧
    ((collarOuterFace S).Nonempty → collarOuterFace S ∈ K.faces) ∧
    (∀ s t, Sum.inr s ∈ S → Sum.inr t ∈ S → s.val ⊆ t.val ∨ t.val ⊆ s.val) ∧
    (∀ w s, Sum.inl w ∈ S → Sum.inr s ∈ S → w ∈ s.val)}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨hS.1, fun T hTS ht => ⟨ht, ?_, ?_, ?_⟩⟩
    · intro hne
      have hsub : collarOuterFace T ⊆ collarOuterFace S := fun _ h =>
        mem_collarOuterFace.mpr (hTS (mem_collarOuterFace.mp h))
      exact (K.isRelLowerSet_faces (hS.2.1 (hne.mono hsub))).2 hsub hne
    · exact fun s t hs ht => hS.2.2.1 s t (hTS hs) (hTS ht)
    · exact fun w s hw hs => hS.2.2.2 w s (hTS hw) (hTS hs)
  singleton_mem := by
    classical
    intro a
    cases a with
    | inl w =>
      refine ⟨Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · have he : collarOuterFace ({Sum.inl w} : Finset (W ⊕ FaceVertex K)) = {w} := by
          ext v
          simp
        rw [he]
        exact fun _ => K.singleton_mem w
      · simp
      · simp
    | inr s =>
      refine ⟨Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · rintro ⟨w, hw⟩
        simpa using (mem_collarOuterFace.mp hw)
      · intro a b ha hb
        simp only [Finset.mem_singleton, Sum.inr.injEq] at ha hb
        subst a
        subst b
        exact Or.inl Finset.Subset.rfl
      · simp

private noncomputable def collarWeights {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) : FaceVertex K → ℝ :=
  fun s => y.val (Sum.inr s) / s.val.card

private lemma collarWeights_nonneg {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) (s : FaceVertex K) : 0 ≤ collarWeights y s :=
  div_nonneg (y.property.1.1 _) (faceCard_pos s).le

private lemma mem_inr_support_of_collarWeights {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {y : Realization (collar K)}
    {s : FaceVertex K} (hs : collarWeights y s ≠ 0) :
    Sum.inr s ∈ coordSupport y.val :=
  mem_coordSupport.mpr fun h => hs (by simp [collarWeights, h])

private lemma collarWeights_nested {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) : NestedWeights (collarWeights y) := by
  intro s t hs ht
  exact (support_mem_faces (collar K) y).2.2.1 s t
    (mem_inr_support_of_collarWeights hs) (mem_inr_support_of_collarWeights ht)

private lemma collarWeights_mass {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) :
    ∑ w, layerSum (collarWeights y) w = ∑ s, y.val (Sum.inr s) := by
  rw [layerSum_total]
  apply Finset.sum_congr rfl
  intro s _
  have hs : (s.val.card : ℝ) ≠ 0 := (faceCard_pos s).ne'
  change (s.val.card : ℝ) * (y.val (Sum.inr s) / s.val.card) = y.val (Sum.inr s)
  field_simp

private noncomputable def collarRadius {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) : unitInterval := by
  refine ⟨∑ s, y.val (Sum.inr s), Finset.sum_nonneg (fun s _ => y.property.1.1 _), ?_⟩
  have hsum := y.property.1.2
  rw [Fintype.sum_sum_type] at hsum
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun w (_ : w ∈ Finset.univ) =>
    y.property.1.1 (Sum.inl w))]

private noncomputable def collarProjection {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (collar K)) : Realization K := by
  classical
  let z : W → ℝ := fun w => y.val (Sum.inl w) + layerSum (collarWeights y) w
  have hzero (w : W) : 0 ≤ layerSum (collarWeights y) w := by
    unfold layerSum
    apply Finset.sum_nonneg
    intro s _
    split <;> simp [collarWeights_nonneg]
  have hsum : ∑ w, z w = 1 := by
    simp only [z, Finset.sum_add_distrib, collarWeights_mass]
    exact (Fintype.sum_sum_type _).symm.trans y.property.1.2
  refine ⟨z, ⟨fun w => add_nonneg (y.property.1.1 _) (hzero w), hsum⟩, ?_⟩
  let S := coordSupport y.val
  have hS : S ∈ (collar K).faces := support_mem_faces _ y
  let A : Finset (FaceVertex K) := Finset.univ.filter (fun a => collarWeights y a ≠ 0)
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hq (a : FaceVertex K) : collarWeights y a = 0 := by
      by_contra h
      have hm : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hA] at hm
      exact Finset.notMem_empty _ hm
    have hs (w : W) : z w = y.val (Sum.inl w) := by
      simp [z, layerSum, hq]
    obtain ⟨w, hw⟩ := support_nonempty (show z ∈ stdSimplex ℝ W from
      ⟨fun w => add_nonneg (y.property.1.1 _) (hzero w), hsum⟩)
    have hm (v : W) (hv : z v ≠ 0) : v ∈ collarOuterFace S := by
      rw [hs] at hv
      exact mem_collarOuterFace.mpr (mem_coordSupport.mpr hv)
    exact ⟨collarOuterFace S, hS.2.1 ⟨w, hm w hw⟩, hm⟩
  · obtain ⟨a, ha, hamax⟩ := exists_max_nested_face hA (by
      intro s hs t ht
      exact collarWeights_nested y s t (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2)
    refine ⟨a.val, a.property, fun w hw => ?_⟩
    by_cases hyw : y.val (Sum.inl w) = 0
    · have hz : layerSum (collarWeights y) w ≠ 0 := by simpa [z, hyw] using hw
      obtain ⟨t, ht, hq⟩ := (layerSum_ne_zero (collarWeights_nonneg y)).mp hz
      exact hamax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩) ht
    · exact hS.2.2.2 w a (mem_coordSupport.mpr hyw)
        (mem_inr_support_of_collarWeights (Finset.mem_filter.mp ha).2)

private noncomputable def collarMap {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (collar K)) : unitInterval × Realization K :=
  (collarRadius y, collarProjection y)

private lemma collarMap_continuous {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Continuous (@collarMap W _ K) := by
  classical
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_finset_sum _ fun s _ =>
      (continuous_apply (Sum.inr s)).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    apply Continuous.add ((continuous_apply (Sum.inl w)).comp continuous_subtype_val)
    apply continuous_finset_sum
    intro s _
    by_cases h : w ∈ s.val
    · simp only [if_pos h, collarWeights]
      exact ((continuous_apply (Sum.inr s)).comp continuous_subtype_val).div_const _
    · simp only [if_neg h]
      exact continuous_const

private lemma collarMap_injective {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Function.Injective (@collarMap W _ K) := by
  intro x y h
  have hr : (collarRadius x).val = (collarRadius y).val := congrArg (fun p => p.1.val) h
  have hp : (collarProjection x).val = (collarProjection y).val := congrArg (fun p => p.2.val) h
  let X := (collarProjection x).val
  have hcl (z : Realization (collar K)) (hz : (collarProjection z).val = X) :
      layerSum (collarWeights z) = fun w => min (X w) (∑ s, collarWeights z s) := by
    funext w
    rw [← hz]
    exact collar_layers_are_clipped (fun v => z.property.1.1 (Sum.inl v))
      (collarWeights_nonneg z) (fun v hv s hs =>
        (support_mem_faces (collar K) z).2.2.2 v s (mem_coordSupport.mpr hv)
          (mem_inr_support_of_collarWeights hs)) w
  have hmass : (∑ w, layerSum (collarWeights x) w) = ∑ w, layerSum (collarWeights y) w := by
    rw [collarWeights_mass, collarWeights_mass]
    exact hr
  have hx := hcl x rfl
  have hy := hcl y hp.symm
  rw [hx, hy] at hmass
  have hqsum : layerSum (collarWeights x) = layerSum (collarWeights y) := by
    rw [hx, hy]
    exact clip_eq_of_mass_eq X hmass
  have hqw := layerSum_injective_on_nonnegative_nested
    (collarWeights_nonneg x) (collarWeights_nonneg y)
    (collarWeights_nested x) (collarWeights_nested y) hqsum
  apply Subtype.ext
  funext a
  cases a with
  | inl w =>
    have hh := congrFun hp w
    change x.val (Sum.inl w) + layerSum (collarWeights x) w =
      y.val (Sum.inl w) + layerSum (collarWeights y) w at hh
    rw [hqsum] at hh
    exact add_right_cancel hh
  | inr s =>
    have hh : x.val (Sum.inr s) / s.val.card = y.val (Sum.inr s) / s.val.card :=
      congrFun hqw s
    exact (div_left_inj' (faceCard_pos s).ne').mp hh

private lemma collarMap_surjective {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Function.Surjective (@collarMap W _ K) := by
  classical
  rintro ⟨r, x⟩
  obtain ⟨p, q, hp, hq, hc, he, hmass, hcontain⟩ := exists_collar_weights K x r
  let z : W ⊕ FaceVertex K → ℝ := Sum.elim p (fun s => s.val.card * q s)
  have hz : z ∈ stdSimplex ℝ (W ⊕ FaceVertex K) := by
    constructor
    · intro a
      cases a with
      | inl w => exact hp w
      | inr s => exact mul_nonneg (faceCard_pos s).le (hq s)
    · rw [Fintype.sum_sum_type]
      change (∑ w, p w) + (∑ s, (s.val.card : ℝ) * q s) = 1
      rw [← layerSum_total, ← Finset.sum_add_distrib]
      simpa only [he] using x.property.1.2
  let S := coordSupport z
  have hq' (s : FaceVertex K) (hs : Sum.inr s ∈ S) : q s ≠ 0 := by
    intro h
    exact mem_coordSupport.mp hs (by simp [z, h])
  have hface : S ∈ (collar K).faces := by
    obtain ⟨a, ha⟩ := support_nonempty hz
    refine ⟨⟨a, mem_coordSupport.mpr ha⟩, ?_, ?_, ?_⟩
    · intro hne
      refine (K.isRelLowerSet_faces (support_mem_faces K x)).2 (fun w hw => ?_) hne
      have hpw : z (Sum.inl w) ≠ 0 := mem_coordSupport.mp (mem_collarOuterFace.mp hw)
      apply mem_coordSupport.mpr
      rw [← he]
      have hqn : 0 ≤ layerSum q w := by
        unfold layerSum
        apply Finset.sum_nonneg
        intro f _
        split <;> simp [hq]
      linarith [lt_of_le_of_ne (hp w) (Ne.symm hpw)]
    · exact fun a b ha hb => hc a b (hq' a ha) (hq' b hb)
    · exact fun w a hw ha => hcontain w (show z (Sum.inl w) ≠ 0 from mem_coordSupport.mp hw) a (hq' a ha)
  let y : Realization (collar K) := ⟨z, hz, S, hface, fun _ h => mem_coordSupport.mpr h⟩
  have hqy : collarWeights y = q := by
    funext s
    have hs : (s.val.card : ℝ) ≠ 0 := (faceCard_pos s).ne'
    change (s.val.card : ℝ) * q s / s.val.card = q s
    field_simp
  refine ⟨y, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change (∑ s, y.val (Sum.inr s)) = r.val
    rw [← collarWeights_mass, hqy, hmass]
  · funext w
    change p w + layerSum (collarWeights y) w = x.val w
    rw [hqy, he]

private noncomputable def collarHomeo {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    Realization (collar K) ≃ₜ unitInterval × Realization K := by
  letI : CompactSpace (Realization (collar K)) :=
    isCompact_iff_compactSpace.mp (realization_isCompact (collar K))
  let e := Equiv.ofBijective (@collarMap W _ K) ⟨collarMap_injective K, collarMap_surjective K⟩
  exact (show Continuous e from collarMap_continuous K).homeoOfEquivCompactToT2

-- The two ends retain their barycentric coordinates and the stars project into the original stars.


open scoped BigOperators

private lemma coordinateMap_at_image {W : Type} [Fintype W] {V : Type u}
    {f : W → V} (hf : Function.Injective f) (x : W → ℝ) (w : W) :
    coordinateMap f x (f w) = x w := by
  classical
  unfold coordinateMap
  apply Finset.sum_eq_single_of_mem w (by simp)
  intro v hv hne
  exact (hne (hf (Finset.mem_filter.mp hv).2)).elim

private lemma coordinateMap_off_image {W : Type} [Fintype W] {V : Type u}
    {f : W → V} (x : W → ℝ) {v : V} (hv : v ∉ Set.range f) :
    coordinateMap f x v = 0 := by
  classical
  unfold coordinateMap
  apply Finset.sum_eq_zero
  intro w hw
  exact (hv ⟨w, (Finset.mem_filter.mp hw).2⟩).elim

private lemma collar_outer_simplicial {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    IsSimplicialMap K (collar K).toPreAbstractSimplicialComplex Sum.inl := by
  classical
  letI : DecidableEq (W ⊕ FaceVertex K) := fun a b => Classical.propDecidable (a = b)
  intro s hs
  have ho : collarOuterFace (s.image (Sum.inl : W → W ⊕ FaceVertex K)) = s := by
    ext w
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.image_nonempty.mpr (K.isRelLowerSet_faces hs).1
  · intro _
    rw [ho]
    exact hs
  · simp
  · simp

private lemma collar_inner_simplicial {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :
    IsSimplicialMap (subdivision K) (collar K).toPreAbstractSimplicialComplex Sum.inr := by
  classical
  letI : DecidableEq (W ⊕ FaceVertex K) := fun a b => Classical.propDecidable (a = b)
  intro s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.image_nonempty.mpr hs.1
  · rintro ⟨w, hw⟩
    simpa using (mem_collarOuterFace.mp hw)
  · intro a b ha hb
    exact hs.2 a (by simpa using ha) b (by simpa using hb)
  · simp

private noncomputable def collarOuter {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization K) : Realization (collar K) :=
  realizeMap Sum.inl (collar_outer_simplicial K) x

private noncomputable def collarInner {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization (subdivision K)) : Realization (collar K) :=
  realizeMap Sum.inr (collar_inner_simplicial K) x

@[simp] private lemma collarOuter_inl {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization K) (w : W) : (collarOuter x).val (Sum.inl w) = x.val w :=
  coordinateMap_at_image Sum.inl_injective x.val w

@[simp] private lemma collarOuter_inr {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization K) (s : FaceVertex K) : (collarOuter x).val (Sum.inr s) = 0 :=
  coordinateMap_off_image x.val (by rintro ⟨w, hw⟩; cases hw)

@[simp] private lemma collarInner_inr {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization (subdivision K)) (s : FaceVertex K) :
    (collarInner x).val (Sum.inr s) = x.val s :=
  coordinateMap_at_image Sum.inr_injective x.val s

@[simp] private lemma collarInner_inl {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization (subdivision K)) (w : W) : (collarInner x).val (Sum.inl w) = 0 :=
  coordinateMap_off_image x.val (by rintro ⟨s, hs⟩; cases hs)

private lemma collarHomeo_outer {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization K) : collarHomeo K (collarOuter x) = (0, x) := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    change (∑ s, (collarOuter x).val (Sum.inr s)) = (0 : ℝ)
    simp
  · apply Subtype.ext
    funext w
    change (collarOuter x).val (Sum.inl w) + layerSum (collarWeights (collarOuter x)) w = _
    simp [layerSum, collarWeights]

private lemma collarHomeo_inner {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (x : Realization (subdivision K)) :
    collarHomeo K (collarInner x) = (1, subdivisionHomeo K x) := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    change (∑ s, (collarInner x).val (Sum.inr s)) = (1 : ℝ)
    simpa only [collarInner_inr] using x.property.1.2
  · apply Subtype.ext
    funext w
    change (collarInner x).val (Sum.inl w) + layerSum (collarWeights (collarInner x)) w =
      layerSum (subdivisionWeights x) w
    simp [layerSum, collarWeights, subdivisionWeights]

private lemma collarProjection_outer_star {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (collar K))
    {w : W} (hw : y.val (Sum.inl w) ≠ 0) : (collarProjection y).val w ≠ 0 := by
  classical
  change y.val (Sum.inl w) + layerSum (collarWeights y) w ≠ 0
  have hn : 0 ≤ layerSum (collarWeights y) w := by
    unfold layerSum
    exact Finset.sum_nonneg fun s _ => by split <;> simp [collarWeights_nonneg]
  exact (add_pos_of_pos_of_nonneg
    (lt_of_le_of_ne (y.property.1.1 _) (Ne.symm hw)) hn).ne'

private lemma collarProjection_inner_star {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (collar K))
    {s : FaceVertex K} {w : W} (hs : y.val (Sum.inr s) ≠ 0) (hw : w ∈ s.val) :
    (collarProjection y).val w ≠ 0 := by
  classical
  change y.val (Sum.inl w) + layerSum (collarWeights y) w ≠ 0
  have hn : 0 ≤ layerSum (collarWeights y) w := by
    unfold layerSum
    exact Finset.sum_nonneg fun a _ => by split <;> simp [collarWeights_nonneg]
  have hz := (layerSum_ne_zero (collarWeights_nonneg y)).mpr
    ⟨s, hw, div_ne_zero hs (faceCard_pos s).ne'⟩
  exact (add_pos_of_nonneg_of_pos (y.property.1.1 _) (lt_of_le_of_ne hn (Ne.symm hz))).ne'

-- The star criterion turns labels into a simplicial map.




private lemma simplicial_of_carries_stars {W : Type} [Fintype W] {V : Type u}
    {P : AbstractSimplicialComplex W} {C : PreAbstractSimplicialComplex V}
    (F : Realization P → (V → ℝ)) (g : W → V) (hF : ∀ x, Carries C (F x))
    (hstar : ∀ (x : Realization P) (w : W), x.val w ≠ 0 → F x (g w) ≠ 0) :
    IsSimplicialMap P C g := by
  classical
  intro s hs
  let x := faceCenter P hs
  obtain ⟨t, ht, he⟩ := hF x
  refine (C.isRelLowerSet_faces ht).2 ?_ ((P.isRelLowerSet_faces hs).1.image g)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact (he _).mp (hstar x w ((mem_faceCenter hs).mpr hw))

private lemma mesh_simplicial_labels {X A : Type} [MetricSpace X] [CompactSpace X] [Fintype A]
    {K : AbstractSimplicialComplex A} (F : X → Realization K) (hF : Continuous F) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {W : Type} [Fintype W] (P : AbstractSimplicialComplex W)
        (p : Realization P → X),
        (∀ (x : Realization P) (w : W), x.val w ≠ 0 →
          dist (p (realizationVertex P w)) (p x) < δ) →
        ∃ g : W → A, IsSimplicialMap P K.toPreAbstractSimplicialComplex g ∧
          ∀ (x : Realization P) (w : W), x.val w ≠ 0 → (F (p x)).val (g w) ≠ 0 := by
  obtain ⟨δ, hδ, label, hlabel⟩ := exists_stable_labels F hF
  refine ⟨δ, hδ, fun P p hp => ?_⟩
  let g := fun w => label (p (realizationVertex P w))
  have hs (x : Realization P) (w) (hw : x.val w ≠ 0) : (F (p x)).val (g w) ≠ 0 :=
    hlabel (p (realizationVertex P w)) (p x) (hp x w hw)
  exact ⟨g, simplicial_of_stars (F ∘ p) g hs, hs⟩

private lemma collar_simplicial_labels {W : Type} [Fintype W] {V : Type u}
    {K : AbstractSimplicialComplex W} {C : PreAbstractSimplicialComplex V}
    (f : W → V) (hf : IsSimplicialMap K C f)
    (v : FaceVertex K → W) (hv : ∀ s, v s ∈ s.val) :
    IsSimplicialMap (collar K) C (Sum.elim f (f ∘ v)) := by
  apply simplicial_of_carries_stars (fun y => coordinateMap f (collarProjection y).val)
    _ (fun y => carries_coordinateMap hf (collarProjection y))
  intro y a ha
  apply (coordinateMap_ne_zero (collarProjection y).property.1.1).mpr
  cases a with
  | inl w => exact ⟨w, rfl, collarProjection_outer_star y ha⟩
  | inr s => exact ⟨v s, rfl, collarProjection_inner_star y ha (hv s)⟩

private noncomputable def starHomotopy {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (F : Realization P → Realization K) (g : W → A)
    (hstar : ∀ (x : Realization P) (w : W), x.val w ≠ 0 → (F x).val (g w) ≠ 0)
    (t : unitInterval) (x : Realization P) : Realization K := by
  let G := realizeMap g (simplicial_of_stars F g hstar) x
  let z : A → ℝ := fun a => (1 - t.val) * (F x).val a + t.val * G.val a
  have hz : ∑ a, z a = 1 := by
    simp [z, Finset.sum_add_distrib, ← Finset.mul_sum, (F x).property.1.2, G.property.1.2]
  refine ⟨z, ⟨fun a => ?_, hz⟩, coordSupport (F x).val, support_mem_faces K (F x), ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) ((F x).property.1.1 a))
      (mul_nonneg t.property.1 (G.property.1.1 a))
  · intro a ha
    apply mem_coordSupport.mpr
    intro hzero
    have hg : G.val a = 0 := by
      by_contra hgn
      have hmap : coordinateMap g x.val a ≠ 0 := hgn
      obtain ⟨w, hw, hn⟩ := (coordinateMap_ne_zero x.property.1.1).mp hmap
      exact (show (F x).val a ≠ 0 from hw ▸ hstar x w hn) hzero
    exact ha (by simp [z, hzero, hg])

private lemma starHomotopy_continuous {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (F : Realization P → Realization K) (hF : Continuous F) (g : W → A)
    (hstar : ∀ (x : Realization P) (w : W), x.val w ≠ 0 → (F x).val (g w) ≠ 0) :
    Continuous (fun p : unitInterval × Realization P => starHomotopy F g hstar p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply a).comp (continuous_subtype_val.comp
      (hF.comp continuous_snd)))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply a).comp (continuous_subtype_val.comp
        ((realizeMap_continuous g (simplicial_of_stars F g hstar)).comp continuous_snd))))

private lemma starHomotopy_endpoints {W A : Type} [Fintype W] [Fintype A]
    {P : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex A}
    (F : Realization P → Realization K) (g : W → A)
    (hstar : ∀ (x : Realization P) (w : W), x.val w ≠ 0 → (F x).val (g w) ≠ 0)
    (x : Realization P) :
    starHomotopy F g hstar 0 x = F x ∧
    starHomotopy F g hstar 1 x = realizeMap g (simplicial_of_stars F g hstar) x := by
  constructor <;> apply Subtype.ext <;> funext a <;> simp [starHomotopy]

private noncomputable def emptySphereTriangulation : SphereTriangulation 0 := by
  let K : AbstractSimplicialComplex Empty := ⊤
  have hs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ :=
    Metric.sphere_eq_empty_of_subsingleton (by norm_num)
  letI : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun x => Set.eq_empty_iff_forall_notMem.mp hs x.val x.property⟩
  letI : IsEmpty (Realization K) := ⟨fun x => by
    obtain ⟨w, _⟩ := support_nonempty x.property.1
    exact isEmptyElim w⟩
  let e : Realization K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x }
  exact ⟨Empty, K, e⟩

private lemma vertex_of_negOneConnected {V : Type u} {C : PreAbstractSimplicialComplex V}
    (hC : IsKConnected C (-1)) : ∃ v : V, {v} ∈ C.faces := by
  classical
  let T := emptySphereTriangulation
  letI : IsEmpty T.Vertex := zeroSphere_empty T
  let f : T.Vertex → V := isEmptyElim
  have hf : IsSimplicialMap T.complex C f := by
    intro s hs
    obtain ⟨w, _⟩ := (T.complex.isRelLowerSet_faces hs).1
    exact isEmptyElim w
  obtain ⟨W, hW, B, j, e, g, hj, he, hg, hr⟩ := hC (-1) le_rfl le_rfl T f hf
  letI := hW
  let x := e.symm ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨w, hw⟩ := support_nonempty x.property.1
  exact ⟨g w, by simpa using hg {w} (B.singleton_mem w)⟩

open scoped BigOperators

private def FaceSizeLE {W : Type} (K : AbstractSimplicialComplex W) (N : ℕ) : Prop :=
  ∀ s ∈ K.faces, s.card ≤ N

private lemma subdivision_size_le {W : Type} {K : AbstractSimplicialComplex W} {N : ℕ}
    (hK : FaceSizeLE K N) : FaceSizeLE (subdivision K) N := by
  classical
  intro S hS
  let f : FaceVertex K → ℕ := fun s => s.val.card
  have hinj : Set.InjOn f (↑S : Set (FaceVertex K)) := by
    intro a ha b hb hab
    apply Subtype.ext
    rcases hS.2 a ha b hb with h | h
    · exact Finset.eq_of_subset_of_card_le h hab.ge
    · exact (Finset.eq_of_subset_of_card_le h hab.le).symm
  rw [← Finset.card_image_of_injOn hinj]
  calc
    (S.image f).card ≤ (Finset.Icc 1 N).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Icc.mpr
        ⟨(K.isRelLowerSet_faces s.property).1.card_pos, hK _ s.property⟩
    _ = N := by simp [Nat.card_Icc]

private noncomputable def faceAverage {W : Type} (p : W → ℝ) (s : Finset W) : ℝ :=
  (∑ w ∈ s, p w) / s.card

private lemma abs_faceAverage_sub_le {W : Type} (p : W → ℝ) {s : Finset W}
    (hs : s.Nonempty) {a d : ℝ} (h : ∀ w ∈ s, |p w - a| ≤ d) :
    |faceAverage p s - a| ≤ d := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have he : (∑ w ∈ s, (p w - a)) = (∑ w ∈ s, p w) - (s.card : ℝ) * a := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [faceAverage, div_sub' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc, ← he]
  calc
    |∑ w ∈ s, (p w - a)| ≤ ∑ w ∈ s, |p w - a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ s, d := Finset.sum_le_sum h
    _ = d * s.card := by simp [mul_comm]

private lemma abs_sub_faceAverage_le {W : Type} (p : W → ℝ) {s : Finset W}
    (hs : s.Nonempty) {a d : ℝ} (h : ∀ w ∈ s, |a - p w| ≤ d) :
    |a - faceAverage p s| ≤ d := by
  rw [abs_sub_comm]
  apply abs_faceAverage_sub_le p hs
  intro w hw
  simpa only [abs_sub_comm (p w) a] using h w hw

private lemma abs_faceAverage_sub_faceAverage_le {W : Type} (p : W → ℝ)
    {s t : Finset W} (hs : s.Nonempty) (ht : t.Nonempty) {d : ℝ}
    (h : ∀ w ∈ s, ∀ v ∈ t, |p w - p v| ≤ d) :
    |faceAverage p s - faceAverage p t| ≤ d := by
  apply abs_faceAverage_sub_le p hs
  intro w hw
  exact abs_sub_faceAverage_le p ht (h w hw)

private lemma faceAverage_contraction {W : Type} (p : W → ℝ)
    {s t : Finset W} (hs : s.Nonempty) (hst : s ⊆ t) {N : ℕ} (hN : t.card ≤ N)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ w ∈ t, ∀ v ∈ t, |p w - p v| ≤ d) :
    |faceAverage p s - faceAverage p t| ≤ (1 - (N : ℝ)⁻¹) * d := by
  classical
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hs.card_pos.trans_le ((Finset.card_le_card hst).trans hN)
  have hq : 0 ≤ 1 - (N : ℝ)⁻¹ := by
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hs.card_pos.trans_le ((Finset.card_le_card hst).trans hN)
    rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ hNpos, one_mul]
    exact hN1
  by_cases he : s = t
  · simp [he, mul_nonneg hq hd]
  let r := t \ s
  have hr : r.Nonempty := Finset.sdiff_nonempty.mpr (fun hts => he (Finset.Subset.antisymm hst hts))
  have hsr : s.card + r.card = t.card := by
    simpa [r, add_comm] using Finset.card_sdiff_add_card_eq_card hst
  have hsr' : (s.card : ℝ) + (r.card : ℝ) = (t.card : ℝ) := by exact_mod_cast hsr
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hr' : 0 < (r.card : ℝ) := by exact_mod_cast hr.card_pos
  have ht' : 0 < (t.card : ℝ) := by linarith
  have hsum : ∑ w ∈ s, p w + ∑ w ∈ r, p w = ∑ w ∈ t, p w := by
    simpa [r, add_comm] using (Finset.sum_sdiff hst : (∑ w ∈ t \ s, p w) + ∑ w ∈ s, p w = _)
  have heq : faceAverage p s - faceAverage p t =
      ((r.card : ℝ) / t.card) * (faceAverage p s - faceAverage p r) := by
    unfold faceAverage
    rw [← hsum]
    field_simp [hs'.ne', hr'.ne', ht'.ne']
    rw [← hsr']
    ring
  have hrat : (r.card : ℝ) / t.card ≤ 1 - (N : ℝ)⁻¹ := by
    have hsN : (t.card : ℝ) ≤ (N : ℝ) * (s.card : ℝ) := by
      have hx : 1 ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
      have hy : (t.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hx)]
    rw [inv_eq_one_div, sub_div' hNpos.ne', one_mul, div_le_div_iff₀ ht' hNpos]
    nlinarith [congrArg (fun x : ℝ => (N : ℝ) * x) hsr']
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hr'.le ht'.le)]
  exact (mul_le_mul_of_nonneg_left
    (abs_faceAverage_sub_faceAverage_le p hs hr
      (fun w hw v hv => h w (hst hw) v (Finset.sdiff_subset hv)))
    (div_nonneg hr'.le ht'.le)).trans (mul_le_mul_of_nonneg_right hrat hd)

private lemma subdivisionHomeo_sum {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) (p : W → ℝ) (y : Realization (subdivision K)) :
    (∑ w : W, (subdivisionHomeo K y).val w * p w) =
      ∑ s : FaceVertex K, y.val s * faceAverage p s.val := by
  classical
  change (∑ w : W, layerSum (subdivisionWeights y) w * p w) = _
  simp only [layerSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun w => w ∈ s.val)) = s.val from Finset.ext (by simp)]
  simp [subdivisionWeights, faceAverage, ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]

private structure MeshRefinement {W : Type} [Fintype W] (K : AbstractSimplicialComplex W)
    (N : ℕ) (d : ℝ) where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  complex : AbstractSimplicialComplex Vertex
  homeo : Realization complex ≃ₜ Realization K
  position : Vertex → W → ℝ
  affine : ∀ x : Realization complex, ∀ w : W,
    (homeo x).val w = ∑ v : Vertex, x.val v * position v w
  faceSize : FaceSizeLE complex N
  mesh : ∀ s ∈ complex.faces, ∀ v ∈ s, ∀ v' ∈ s, ∀ w : W,
    |position v w - position v' w| ≤ d

private instance {W : Type} [Fintype W] {K : AbstractSimplicialComplex W} {N : ℕ} {d : ℝ}
    (R : MeshRefinement K N d) : Fintype R.Vertex := R.vertexFintype

private noncomputable def MeshRefinement.baseWithSize {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) {N : ℕ} (hN : FaceSizeLE K N) :
    MeshRefinement K N 1 := by
  classical
  refine ⟨W, K, Homeomorph.refl _, fun v w => if v = w then 1 else 0,
    ?_, hN, ?_⟩
  · intro x w
    simp
  · intro s hs a ha b hb w
    split <;> split <;> norm_num

private noncomputable def MeshRefinement.base {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) : MeshRefinement K (Fintype.card W) 1 :=
  MeshRefinement.baseWithSize K (fun s _ => Finset.card_le_univ s)

private noncomputable def MeshRefinement.step {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {N : ℕ} {d : ℝ}
    (R : MeshRefinement K N d) (hd : 0 ≤ d) :
    MeshRefinement K N ((1 - (N : ℝ)⁻¹) * d) := by
  classical
  refine ⟨FaceVertex R.complex, subdivision R.complex,
    (subdivisionHomeo R.complex).trans R.homeo,
    fun s w => faceAverage (fun v => R.position v w) s.val, ?_,
    subdivision_size_le R.faceSize, ?_⟩
  · intro x w
    exact (R.affine (subdivisionHomeo R.complex x) w).trans
      (subdivisionHomeo_sum _ (fun v => R.position v w) x)
  · intro S hS s hs t ht w
    rcases hS.2 s hs t ht with h | h
    · exact faceAverage_contraction _ (R.complex.isRelLowerSet_faces s.property).1 h
        (R.faceSize _ t.property) hd (fun a ha b hb => R.mesh _ t.property a ha b hb w)
    · rw [abs_sub_comm]
      exact faceAverage_contraction _ (R.complex.isRelLowerSet_faces t.property).1 h
        (R.faceSize _ s.property) hd (fun a ha b hb => R.mesh _ s.property a ha b hb w)

private lemma MeshRefinement.star_le {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {N : ℕ} {d : ℝ}
    (R : MeshRefinement K N d) (hd : 0 ≤ d)
    (x : Realization R.complex) (v : R.Vertex) (hv : x.val v ≠ 0) :
    dist (R.homeo (realizationVertex R.complex v)) (R.homeo x) ≤ d := by
  classical
  change dist (R.homeo (realizationVertex R.complex v)).val (R.homeo x).val ≤ d
  apply (dist_pi_le_iff hd).mpr
  intro w
  have hver : (R.homeo (realizationVertex R.complex v)).val w = R.position v w := by
    rw [R.affine]
    simp [realizationVertex, Pi.single_apply]
  rw [Real.dist_eq, hver, R.affine]
  have he : R.position v w - ∑ j : R.Vertex, x.val j * R.position j w =
      ∑ j : R.Vertex, x.val j * (R.position v w - R.position j w) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.1.2, one_mul]
  rw [he]
  calc
    |∑ j : R.Vertex, x.val j * (R.position v w - R.position j w)| ≤
        ∑ j : R.Vertex, |x.val j * (R.position v w - R.position j w)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : R.Vertex, x.val j * d := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : x.val j = 0
      · simp [hj]
      rw [abs_mul, abs_of_nonneg (x.property.1.1 j)]
      exact mul_le_mul_of_nonneg_left
        (R.mesh _ (support_mem_faces R.complex x) v (mem_coordSupport.mpr hv)
          j (mem_coordSupport.mpr hj) w) (x.property.1.1 j)
    _ = d := by rw [← Finset.sum_mul, x.property.1.2, one_mul]

private noncomputable def meshRefinementAt {W : Type} [Fintype W]
    (K : AbstractSimplicialComplex W) {N : ℕ} (hN : FaceSizeLE K N) (m : ℕ) :
    MeshRefinement K N ((1 - (N : ℝ)⁻¹) ^ m) := by
  have hq : 0 ≤ 1 - (N : ℝ)⁻¹ := by
    by_cases h : N = 0
    · simp [h]
    have hp : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < N), one_mul]
    exact hp
  induction m with
  | zero => simpa using MeshRefinement.baseWithSize K hN
  | succ m ih => simpa only [pow_succ'] using ih.step (pow_nonneg hq m)

open scoped BigOperators

private lemma mapped_face_lower {A W : Type} {K : AbstractSimplicialComplex A}
    (j : A ↪ W) {s t : Finset W} (hst : s ⊆ t) (hs : s.Nonempty)
    (ht : ∃ r ∈ K.faces, r.map j = t) :
    ∃ r ∈ K.faces, r.map j = s := by
  classical
  obtain ⟨r, hr, rfl⟩ := ht
  let r' := r.filter fun a => j a ∈ s
  have he : r'.map j = s := by
    ext w
    constructor
    · rintro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp ha).2
    · intro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hst hw)
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hw⟩, rfl⟩
  refine ⟨r', (K.isRelLowerSet_faces hr).2 (Finset.filter_subset _ _) ?_, he⟩
  simpa only [← he, Finset.map_nonempty] using hs

private def glueComplex {A B W : Type} (P : AbstractSimplicialComplex A)
    (Q : AbstractSimplicialComplex B) (j : A ↪ W) (k : B ↪ W)
    (hcover : ∀ w : W, w ∈ Set.range j ∨ w ∈ Set.range k) :
    AbstractSimplicialComplex W where
  faces := {s | (∃ t ∈ P.faces, t.map j = s) ∨ (∃ t ∈ Q.faces, t.map k = s)}
  isRelLowerSet_faces := by
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨by simpa using (P.isRelLowerSet_faces ht).1,
        fun _ hsub hne => Or.inl (mapped_face_lower j hsub hne ⟨t, ht, rfl⟩)⟩
    · exact ⟨by simpa using (Q.isRelLowerSet_faces ht).1,
        fun _ hsub hne => Or.inr (mapped_face_lower k hsub hne ⟨t, ht, rfl⟩)⟩
  singleton_mem := by
    intro w
    rcases hcover w with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨{a}, P.singleton_mem _, by simp⟩
    · exact Or.inr ⟨{b}, Q.singleton_mem _, by simp⟩

private lemma glue_left_simplicial {A B W : Type} {P : AbstractSimplicialComplex A}
    {Q : AbstractSimplicialComplex B} {j : A ↪ W} {k : B ↪ W}
    {hcover : ∀ w : W, w ∈ Set.range j ∨ w ∈ Set.range k} :
    IsSimplicialMap P (glueComplex P Q j k hcover).toPreAbstractSimplicialComplex j := by
  classical
  intro s hs
  exact Or.inl ⟨s, hs, Finset.map_eq_image _ _⟩

private lemma glue_right_simplicial {A B W : Type} {P : AbstractSimplicialComplex A}
    {Q : AbstractSimplicialComplex B} {j : A ↪ W} {k : B ↪ W}
    {hcover : ∀ w : W, w ∈ Set.range j ∨ w ∈ Set.range k} :
    IsSimplicialMap Q (glueComplex P Q j k hcover).toPreAbstractSimplicialComplex k := by
  classical
  intro s hs
  exact Or.inr ⟨s, hs, Finset.map_eq_image _ _⟩

private lemma realizeEmbedding_eq_iff {A W : Type} [Fintype A] [Fintype W]
    {P : AbstractSimplicialComplex A} {Q : AbstractSimplicialComplex W}
    (j : A ↪ W) (hj : IsSimplicialMap P Q.toPreAbstractSimplicialComplex j)
    (x : Realization P) (y : Realization Q) :
    realizeMap j hj x = y ↔ (∀ a, y.val (j a) = x.val a) ∧
      (∀ w ∉ Set.range j, y.val w = 0) := by
  constructor
  · rintro rfl
    exact ⟨coordinateMap_at_image j.injective x.val,
      fun _ hw => coordinateMap_off_image x.val hw⟩
  · rintro ⟨ha, hz⟩
    apply Subtype.ext
    funext w
    by_cases hw : w ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hw
      exact (coordinateMap_at_image j.injective x.val a).trans (ha a).symm
    · exact (coordinateMap_off_image x.val hw).trans (hz w hw).symm

private lemma realizeEmbedding_injective {A W : Type} [Fintype A] [Fintype W]
    {P : AbstractSimplicialComplex A} {Q : AbstractSimplicialComplex W}
    (j : A ↪ W) (hj : IsSimplicialMap P Q.toPreAbstractSimplicialComplex j) :
    Function.Injective (realizeMap j hj) := by
  intro x y h
  apply Subtype.ext
  funext a
  exact ((realizeEmbedding_eq_iff j hj x _).mp h).1 a |>.symm.trans
    (coordinateMap_at_image j.injective y.val a)

private lemma exists_realizeEmbedding_eq {A W : Type} [Fintype A] [Fintype W]
    {P : AbstractSimplicialComplex A} {Q : AbstractSimplicialComplex W}
    (j : A ↪ W) (hj : IsSimplicialMap P Q.toPreAbstractSimplicialComplex j)
    (y : Realization Q) {s : Finset A} (hs : s ∈ P.faces)
    (hy : ∀ w, y.val w ≠ 0 → w ∈ s.map j) :
    ∃ x : Realization P, realizeMap j hj x = y := by
  classical
  have hz : ∀ w ∉ Set.range j, y.val w = 0 := by
    intro w hw
    by_contra hn
    obtain ⟨a, _, he⟩ := Finset.mem_map.mp (hy w hn)
    exact hw ⟨a, he⟩
  let x : Realization P := ⟨fun a => y.val (j a), ⟨fun a => y.property.1.1 _, by
    rw [← Finset.sum_map]
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · exact y.property.1.2
    · intro w _ hw
      apply hz w
      rintro ⟨a, rfl⟩
      exact hw (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩, s, hs, by
      intro a ha
      obtain ⟨v, hv, he⟩ := Finset.mem_map.mp (hy (j a) ha)
      exact j.injective he ▸ hv⟩
  exact ⟨x, (realizeEmbedding_eq_iff j hj x y).mpr ⟨fun _ => rfl, hz⟩⟩

private lemma glue_surjective {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    {P : AbstractSimplicialComplex A} {Q : AbstractSimplicialComplex B}
    {j : A ↪ W} {k : B ↪ W} {hcover : ∀ w : W, w ∈ Set.range j ∨ w ∈ Set.range k} :
    Function.Surjective (Sum.elim (realizeMap j (glue_left_simplicial (P := P) (Q := Q) (hcover := hcover)))
      (realizeMap k (glue_right_simplicial (P := P) (Q := Q) (hcover := hcover)))) := by
  intro x
  obtain ⟨s, hs, hx⟩ := x.property.2
  rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨y, hy⟩ := exists_realizeEmbedding_eq j glue_left_simplicial x ht hx
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, hy⟩ := exists_realizeEmbedding_eq k glue_right_simplicial x ht hx
    exact ⟨Sum.inr y, hy⟩

private lemma glue_simplicial {A B W : Type} {V : Type u}
    {P : AbstractSimplicialComplex A} {Q : AbstractSimplicialComplex B}
    {j : A ↪ W} {k : B ↪ W} {hcover : ∀ w : W, w ∈ Set.range j ∨ w ∈ Set.range k}
    {C : PreAbstractSimplicialComplex V} {g : W → V}
    (hA : IsSimplicialMap P C (g ∘ j)) (hB : IsSimplicialMap Q C (g ∘ k)) :
    IsSimplicialMap (glueComplex P Q j k hcover) C g := by
  classical
  rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · simpa only [Finset.map_eq_image, Finset.image_image] using hA t ht
  · simpa only [Finset.map_eq_image, Finset.image_image] using hB t ht

private lemma glue_homeo {X Y Z U : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace U] [CompactSpace X] [CompactSpace Y]
    [CompactSpace Z] [T2Space Z] [T2Space U]
    {a : X → Z} {b : Y → Z} (ha : Continuous a) (hb : Continuous b)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (hz : Function.Surjective (Sum.elim a b))
    {c : X → U} {d : Y → U} (hc : Continuous c) (hd : Continuous d)
    (hci : Function.Injective c) (hdi : Function.Injective d)
    (hu : Function.Surjective (Sum.elim c d))
    (he : ∀ x y, a x = b y ↔ c x = d y) :
    ∃ e : Z ≃ₜ U, (∀ x, e (a x) = c x) ∧ (∀ y, e (b y) = d y) := by
  classical
  let q := Sum.elim a b
  let r := Sum.elim c d
  have hqr (p t : X ⊕ Y) : q p = q t ↔ r p = r t := by
    cases p with
    | inl x =>
      cases t with
      | inl y => exact (hai.eq_iff).trans hci.eq_iff.symm
      | inr y => exact he x y
    | inr x =>
      cases t with
      | inl y => exact (eq_comm.trans (he y x)).trans eq_comm
      | inr y => exact (hbi.eq_iff).trans hdi.eq_iff.symm
  let F := r ∘ Function.surjInv hz
  have hF (p : X ⊕ Y) : F (q p) = r p := by
    apply (hqr _ _).mp
    exact Function.surjInv_eq hz (q p)
  have hFc : Continuous F := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hz
      (continuous_sum_dom.mpr ⟨ha, hb⟩)).continuous_iff.mpr
    have hr : Continuous r := continuous_sum_dom.mpr ⟨hc, hd⟩
    exact hr.congr (fun p => (hF p).symm)
  have hFs : Function.Surjective F := by
    intro u
    obtain ⟨p, hp⟩ := hu u
    exact ⟨q p, (hF p).trans hp⟩
  have hFi : Function.Injective F := by
    intro z z' h
    obtain ⟨p, rfl⟩ := hz z
    obtain ⟨p', rfl⟩ := hz z'
    rw [hF, hF] at h
    exact (hqr p p').mpr h
  let e := Equiv.ofBijective F ⟨hFi, hFs⟩
  exact ⟨(show Continuous e from hFc).homeoOfEquivCompactToT2, fun x => hF (Sum.inl x), fun y => hF (Sum.inr y)⟩

private abbrev UnitBall (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

private noncomputable def radialBall {n : ℕ} (T : SphereTriangulation n)
    (r : unitInterval) (x : Realization T.complex) : UnitBall n :=
  coneHomeo T (conePoint r x)

private lemma radialBall_val {n : ℕ} (T : SphereTriangulation n)
    (r : unitInterval) (x : Realization T.complex) :
    (radialBall T r x).val = r.val • (T.homeo x).val :=
  coneForward_point T r x

private lemma radialBall_continuous {n : ℕ} (T : SphereTriangulation n) :
    Continuous (fun p : unitInterval × Realization T.complex => radialBall T p.1 p.2) :=
  (coneHomeo T).continuous.comp (conePoint_continuous (K := T.complex))

private noncomputable def shellRad (t : unitInterval) : unitInterval :=
  ⟨1 - t.val / 2, by linarith [t.property.2], by linarith [t.property.1]⟩

private noncomputable def shellBall {n : ℕ} (T : SphereTriangulation n)
    (p : unitInterval × Realization T.complex) : UnitBall n :=
  radialBall T (shellRad p.1) p.2

private lemma shellBall_continuous {n : ℕ} (T : SphereTriangulation n) :
    Continuous (shellBall T) := by
  have h : Continuous (fun p : unitInterval × Realization T.complex => shellRad p.1) := by
    apply Continuous.subtype_mk
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const _)
  exact (radialBall_continuous T).comp (h.prodMk continuous_snd)

private lemma shellBall_norm {n : ℕ} (T : SphereTriangulation n)
    (p : unitInterval × Realization T.complex) :
    ‖(shellBall T p).val‖ = 1 - p.1.val / 2 := by
  unfold shellBall
  rw [radialBall_val, norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg (shellRad p.1).property.1]
  rfl

private lemma shellBall_injective {n : ℕ} (T : SphereTriangulation n) :
    Function.Injective (shellBall T) := by
  intro p q h
  have ht : p.1 = q.1 := by
    apply Subtype.ext
    have he := congrArg (fun x : UnitBall n => ‖x.val‖) h
    rw [shellBall_norm, shellBall_norm] at he
    linarith
  have he := congrArg Subtype.val h
  change (radialBall T (shellRad p.1) p.2).val = (radialBall T (shellRad q.1) q.2).val at he
  rw [radialBall_val, radialBall_val, ← ht] at he
  have hp : (shellRad p.1).val ≠ 0 := by
    change 1 - p.1.val / 2 ≠ 0
    linarith [p.1.property.2]
  exact Prod.ext ht (T.homeo.injective (Subtype.ext ((smul_right_injective _ hp) he)))

private lemma unitBall_norm_le {n : ℕ} (z : UnitBall n) : ‖z.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using z.property

private noncomputable def halfBall {n : ℕ} (z : UnitBall n) : UnitBall n :=
  ⟨(1 / 2 : ℝ) • z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [unitBall_norm_le z]⟩

private lemma halfBall_continuous {n : ℕ} : Continuous (@halfBall n) :=
  ((show Continuous (fun _ : UnitBall n => (1 / 2 : ℝ)) from continuous_const).smul
    continuous_subtype_val).subtype_mk _

private lemma halfBall_injective {n : ℕ} : Function.Injective (@halfBall n) := by
  intro x y h
  apply Subtype.ext
  exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) (congrArg Subtype.val h)

private lemma shellBall_eq_halfBall_iff {n : ℕ} (T : SphereTriangulation n)
    (p : unitInterval × Realization T.complex) (z : UnitBall n) :
    shellBall T p = halfBall z ↔ p.1 = 1 ∧ z.val = (T.homeo p.2).val := by
  have hnorm : ‖(halfBall z).val‖ = ‖z.val‖ / 2 := by
    change ‖(1 / 2 : ℝ) • z.val‖ = _
    rw [norm_smul]
    norm_num
    ring
  have heq (h : p.1 = 1) :
      (shellBall T p).val = (1 / 2 : ℝ) • (T.homeo p.2).val := by
    unfold shellBall
    rw [radialBall_val, h]
    change (1 - 1 / 2 : ℝ) • _ = _
    norm_num
  constructor
  · intro h
    have he := congrArg (fun x : UnitBall n => ‖x.val‖) h
    rw [shellBall_norm, hnorm] at he
    have hp : p.1 = 1 := Subtype.ext (by change p.1.val = 1; linarith [p.1.property.2, unitBall_norm_le z])
    refine ⟨hp, (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) ?_⟩
    change (1 / 2 : ℝ) • z.val = (1 / 2 : ℝ) • (T.homeo p.2).val
    rw [← heq hp, h]
    rfl
  · rintro ⟨ht, hz⟩
    apply Subtype.ext
    rw [heq ht]
    change _ = (1 / 2 : ℝ) • z.val
    rw [hz]

private lemma shell_half_surjective {n : ℕ} (T : SphereTriangulation n) :
    Function.Surjective (Sum.elim (shellBall T) halfBall) := by
  intro z
  by_cases h : ‖z.val‖ ≤ 1 / 2
  · let w : UnitBall n := ⟨(2 : ℝ) • z.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      norm_num
      linarith⟩
    refine ⟨Sum.inr w, Subtype.ext ?_⟩
    change (1 / 2 : ℝ) • ((2 : ℝ) • z.val) = z.val
    rw [smul_smul]
    norm_num
  · let r := ‖z.val‖
    have hr : 0 < r := by dsimp [r]; linarith
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨r⁻¹ • z.val, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'⟩
    let t : unitInterval := ⟨2 * (1 - r), by linarith [unitBall_norm_le z], by dsimp [r]; linarith⟩
    refine ⟨Sum.inl (t, T.homeo.symm v), Subtype.ext ?_⟩
    change (shellBall T (t, T.homeo.symm v)).val = z.val
    unfold shellBall
    rw [radialBall_val, T.homeo.apply_symm_apply]
    have he : (shellRad t).val = r := by change 1 - (2 * (1 - r)) / 2 = r; ring
    rw [he]
    change r • (r⁻¹ • z.val) = z.val
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private noncomputable def subdivisionTriangulation {n : ℕ} (T : SphereTriangulation n) :
    SphereTriangulation n :=
  ⟨FaceVertex T.complex, subdivision T.complex, (subdivisionHomeo T.complex).trans T.homeo⟩

private lemma collar_eq_inner_of_outer_zero {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} (y : Realization (collar K))
    (hy : ∀ w, y.val (Sum.inl w) = 0) :
    ∃ x : Realization (subdivision K), collarInner x = y := by
  let p := collarHomeo K y
  let x := (subdivisionHomeo K).symm p.2
  refine ⟨x, (collarHomeo K).injective ?_⟩
  rw [collarHomeo_inner, Homeomorph.apply_symm_apply]
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (1 : ℝ) = ∑ s, y.val (Sum.inr s)
  have h := y.property.1.2
  rw [Fintype.sum_sum_type] at h
  simpa [hy] using h.symm

private def sumInl (A B : Type) : A ↪ A ⊕ B := ⟨Sum.inl, Sum.inl_injective⟩
private def sumInr (A B : Type) : B ↪ A ⊕ B := ⟨Sum.inr, Sum.inr_injective⟩

private def collarInto {W A : Type} {K : AbstractSimplicialComplex W} (j : FaceVertex K ↪ A) :
    (W ⊕ FaceVertex K) ↪ (W ⊕ A) where
  toFun := Sum.map id j
  inj' := by
    rintro (w | s) (v | t) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (j.injective (Sum.inr_injective h))

private lemma collar_ballExtension {n : ℕ} {V : Type u} (T : SphereTriangulation n)
    {C : PreAbstractSimplicialComplex V} (g : T.Vertex ⊕ FaceVertex T.complex → V)
    (hg : IsSimplicialMap (collar T.complex) C g)
    (h : HasBallExtension (subdivisionTriangulation T) C (g ∘ Sum.inr)) :
    HasBallExtension T C (g ∘ Sum.inl) := by
  classical
  obtain ⟨A, hA, B, j, e, f, hj, he, hf, hfg⟩ := h
  change FaceVertex T.complex ↪ A at j
  letI := hA
  let J := collarInto j
  let L := sumInl T.Vertex A
  let R := sumInr T.Vertex A
  have hcover (w : T.Vertex ⊕ A) : w ∈ Set.range J ∨ w ∈ Set.range R := by
    cases w with
    | inl w => exact Or.inl ⟨Sum.inl w, rfl⟩
    | inr w => exact Or.inr ⟨w, rfl⟩
  let P := collar T.complex
  let U := glueComplex P B J R hcover
  let a : Realization P → Realization U := realizeMap J glue_left_simplicial
  let b : Realization B → Realization U := realizeMap R glue_right_simplicial
  have ha_out (y : Realization P) (w : T.Vertex) : (a y).val (Sum.inl w) = y.val (Sum.inl w) :=
    coordinateMap_at_image J.injective y.val (Sum.inl w)
  have ha_in (y : Realization P) (s : FaceVertex T.complex) :
      (a y).val (Sum.inr (j s)) = y.val (Sum.inr s) :=
    coordinateMap_at_image J.injective y.val (Sum.inr s)
  have ha_off (y : Realization P) (v : A) (hv : v ∉ Set.range j) :
      (a y).val (Sum.inr v) = 0 := by
    apply coordinateMap_off_image
    rintro ⟨w | s, h⟩
    · cases h
    · exact hv ⟨s, Sum.inr_injective h⟩
  have hb_out (z : Realization B) (w : T.Vertex) : (b z).val (Sum.inl w) = 0 := by
    apply coordinateMap_off_image
    rintro ⟨v, h⟩
    cases h
  have hb_in (z : Realization B) (v : A) : (b z).val (Sum.inr v) = z.val v :=
    coordinateMap_at_image R.injective z.val v
  have hinner (x : Realization (subdivision T.complex)) (z : Realization B) :
      a (collarInner x) = b z ↔ (e z).val = (T.homeo (subdivisionHomeo T.complex x)).val := by
    rw [show (e z).val = (T.homeo (subdivisionHomeo T.complex x)).val ↔
      (∀ s : FaceVertex T.complex, z.val (j s) = x.val s) ∧
        (∀ v ∉ Set.range j, z.val v = 0) from he x z]
    constructor
    · intro h
      have h' (v : A) := congrArg (fun y : Realization U => y.val (Sum.inr v)) h
      refine ⟨fun s => ?_, fun v hv => ?_⟩
      · exact ((hb_in z (j s)).symm.trans (h' (j s)).symm).trans
          ((ha_in (collarInner x) s).trans (collarInner_inr x s))
      · simpa only [ha_off _ _ hv, hb_in] using (h' v).symm
    · rintro ⟨hx, hz⟩
      apply Subtype.ext
      funext w
      cases w with
      | inl w => simp only [ha_out, hb_out, collarInner_inl]
      | inr v =>
        by_cases hv : v ∈ Set.range j
        · obtain ⟨s, rfl⟩ := hv
          rw [ha_in, hb_in, collarInner_inr, hx]
        · rw [ha_off _ _ hv, hb_in, hz _ hv]
  let c := shellBall T ∘ collarHomeo T.complex
  let d := halfBall ∘ e
  have hcross (y : Realization P) (z : Realization B) : a y = b z ↔ c y = d z := by
    have heq (x : Realization (subdivision T.complex)) :
        c (collarInner x) = d z ↔ (e z).val = (T.homeo (subdivisionHomeo T.complex x)).val := by
      change shellBall T (collarHomeo T.complex (collarInner x)) = halfBall (e z) ↔ _
      rw [collarHomeo_inner, shellBall_eq_halfBall_iff]
      exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := collar_eq_inner_of_outer_zero y (fun w => by
        rw [← ha_out, h, hb_out])
      exact (heq x).mpr ((hinner x z).mp h)
    · intro h
      have ht := ((shellBall_eq_halfBall_iff T (collarHomeo T.complex y) (e z)).mp h).1
      let x := (subdivisionHomeo T.complex).symm (collarHomeo T.complex y).2
      have hx : collarInner x = y := by
        apply (collarHomeo T.complex).injective
        rw [collarHomeo_inner, Homeomorph.apply_symm_apply]
        exact Prod.ext ht.symm rfl
      rw [← hx] at h ⊢
      exact (hinner x z).mpr ((heq x).mp h)
  have hsurj : Function.Surjective (Sum.elim c d) := by
    intro z
    obtain ⟨p | y, hy⟩ := shell_half_surjective T z
    · exact ⟨Sum.inl ((collarHomeo T.complex).symm p), by simpa [c] using hy⟩
    · exact ⟨Sum.inr (e.symm y), by simpa [d] using hy⟩
  letI : CompactSpace (Realization P) := isCompact_iff_compactSpace.mp (realization_isCompact P)
  letI : CompactSpace (Realization B) := isCompact_iff_compactSpace.mp (realization_isCompact B)
  letI : CompactSpace (Realization U) := isCompact_iff_compactSpace.mp (realization_isCompact U)
  obtain ⟨H, hHa, _⟩ := glue_homeo
    (realizeMap_continuous J glue_left_simplicial) (realizeMap_continuous R glue_right_simplicial)
    (realizeEmbedding_injective J glue_left_simplicial)
    (realizeEmbedding_injective R glue_right_simplicial) glue_surjective
    ((shellBall_continuous T).comp (collarHomeo T.complex).continuous)
    (halfBall_continuous.comp e.continuous)
    ((shellBall_injective T).comp (collarHomeo T.complex).injective)
    (halfBall_injective.comp e.injective) hsurj hcross
  let G : T.Vertex ⊕ A → V := Sum.elim (g ∘ Sum.inl) f
  have hGJ : G ∘ J = g := by
    funext w
    cases w with
    | inl w => rfl
    | inr s => exact hfg s
  have hGR : G ∘ R = f := rfl
  refine ⟨T.Vertex ⊕ A, inferInstance, U, L, H, G, ?_, ?_,
    glue_simplicial (hGJ.symm ▸ hg) (hGR.symm ▸ hf), fun _ => rfl⟩
  · intro s hs
    apply Or.inl
    refine ⟨s.map (sumInl _ _), ?_, ?_⟩
    · letI : DecidableEq (T.Vertex ⊕ FaceVertex T.complex) :=
        fun a b => Classical.propDecidable (a = b)
      rw [Finset.map_eq_image]
      exact collar_outer_simplicial T.complex s hs
    · rw [Finset.map_map]
      rfl
  · intro x y
    have hbound : (H (a (collarOuter x))).val = (T.homeo x).val := by
      rw [hHa]
      change (shellBall T (collarHomeo T.complex (collarOuter x))).val = _
      rw [collarHomeo_outer, shellBall, radialBall_val]
      change (1 - (0 : ℝ) / 2) • _ = _
      simp
    rw [← hbound]
    have heq : (H y).val = (H (a (collarOuter x))).val ↔ a (collarOuter x) = y := by
      exact ⟨fun h => (H.injective (Subtype.ext h)).symm, fun h => by rw [h]⟩
    rw [heq]
    constructor
    · rintro rfl
      refine ⟨fun w => ?_, fun w hw => ?_⟩
      · exact (ha_out _ w).trans (collarOuter_inl _ _)
      · cases w with
        | inl w => exact (hw ⟨w, rfl⟩).elim
        | inr v =>
          by_cases hv : v ∈ Set.range j
          · obtain ⟨s, rfl⟩ := hv
            rw [ha_in, collarOuter_inr]
          · exact ha_off _ _ hv
    · rintro ⟨hx, hz⟩
      apply Subtype.ext
      funext w
      cases w with
      | inl w => exact (ha_out _ w).trans ((collarOuter_inl _ _).trans (hx w).symm)
      | inr v =>
        have hzero := hz (Sum.inr v) (by rintro ⟨w, hw⟩; cases hw)
        rw [hzero]
        by_cases hv : v ∈ Set.range j
        · obtain ⟨s, rfl⟩ := hv
          rw [ha_in, collarOuter_inr]
        · exact ha_off _ _ hv

open scoped BigOperators

private lemma stable_carries_labels {X : Type} [MetricSpace X] [CompactSpace X]
    {V : Type u} {C : PreAbstractSimplicialComplex V}
    (F : X → V → ℝ) (hF : Continuous F) (hC : ∀ x, Carries C (F x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ label : X → V,
      ∀ x y, dist x y < δ → F y (label x) ≠ 0 := by
  let U := fun v : V => {x : X | F x v ≠ 0}
  have hU (v : V) : IsOpen (U v) :=
    isOpen_ne_fun ((continuous_apply v).comp hF) continuous_const
  have hcover : (Set.univ : Set X) ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨s, hs, hxs⟩ := hC x
    obtain ⟨v, hv⟩ := (C.isRelLowerSet_faces hs).1
    exact Set.mem_iUnion.mpr ⟨v, (hxs v).mpr hv⟩
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  have hL (x : X) : ∃ v, Metric.ball x δ ⊆ U v := hδ' x (Set.mem_univ _)
  choose label hlabel using hL
  exact ⟨δ, hδ, label, fun x y hxy => hlabel x (by simpa [Metric.mem_ball, dist_comm] using hxy)⟩

private lemma subdivision_vertex_center {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (s : FaceVertex K) :
    subdivisionHomeo K (realizationVertex (subdivision K) s) = faceCenter K s.property := by
  classical
  apply Subtype.ext
  funext w
  change layerSum (subdivisionWeights (realizationVertex (subdivision K) s)) w = _
  unfold layerSum
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · by_cases hw : w ∈ s.val <;> simp [subdivisionWeights, realizationVertex, faceCenter, hw, one_div]
  · intro t _ ht
    simp only [subdivisionWeights, realizationVertex]
    simp [Pi.single_apply, ht]

private lemma subdivision_star {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    (y : Realization (subdivision K)) {s : FaceVertex K} {w : W}
    (hy : y.val s ≠ 0) (hw : w ∈ s.val) :
    (subdivisionHomeo K y).val w ≠ 0 := by
  apply (layerSum_ne_zero (subdivisionWeights_nonneg y)).mpr
  exact ⟨s, hw, div_ne_zero hy (faceCard_pos s).ne'⟩

private noncomputable def MeshRefinement.triangulation {n : ℕ} (T : SphereTriangulation n)
    {N : ℕ} {d : ℝ} (R : MeshRefinement T.complex N d) : SphereTriangulation n :=
  ⟨R.Vertex, R.complex, R.homeo.trans T.homeo⟩

private lemma MeshRefinement.triangulation_step {n : ℕ} (T : SphereTriangulation n)
    {N : ℕ} {d : ℝ} (R : MeshRefinement T.complex N d) (hd : 0 ≤ d) :
    (R.step hd).triangulation T = subdivisionTriangulation (R.triangulation T) := by
  rfl

private lemma MeshRefinement.triangulation_base {n : ℕ} (T : SphereTriangulation n) :
    (MeshRefinement.base T.complex).triangulation T = T := by
  rfl

private lemma MeshRefinement.collar_inner_le {W : Type} [Fintype W]
    {K : AbstractSimplicialComplex W} {N : ℕ} {d : ℝ} (R : MeshRefinement K N d) (hd : 0 ≤ d)
    (y : Realization (collar R.complex)) (s : FaceVertex R.complex) (hs : y.val (Sum.inr s) ≠ 0) :
    dist (R.homeo (subdivisionHomeo R.complex (realizationVertex (subdivision R.complex) s)))
      (R.homeo (collarProjection y)) ≤ 2 * d := by
  obtain ⟨v, hv⟩ := (R.complex.isRelLowerSet_faces s.property).1
  rw [subdivision_vertex_center]
  exact (dist_triangle _ (R.homeo (realizationVertex R.complex v)) _).trans (by
    rw [two_mul, dist_comm (R.homeo (faceCenter R.complex s.property))]
    exact add_le_add (R.star_le hd _ _ ((mem_faceCenter s.property).mpr hv))
      (R.star_le hd _ _ (collarProjection_inner_star y hs hv)))

private noncomputable def gridRad (N j : ℕ) (h : j ≤ N) : unitInterval :=
  ⟨if N = 0 then 0 else (j : ℝ) / N, by split <;> positivity, by
    split
    · norm_num
    · have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by assumption : N ≠ 0)
      rw [div_le_iff₀ hN, one_mul]
      exact_mod_cast h⟩

private lemma gridRad_zero (N : ℕ) :
    gridRad N 0 (Nat.zero_le _) = 0 := by
  apply Subtype.ext
  simp [gridRad]

private lemma gridRad_self {N : ℕ} (hN : 0 < N) :
    gridRad N N le_rfl = 1 := by
  apply Subtype.ext
  simp [gridRad, hN.ne', (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]

private lemma gridRad_step {N j : ℕ} (hj : j + 1 ≤ N) :
    dist (gridRad N (j + 1) hj) (gridRad N j (Nat.le_of_succ_le hj)) = 1 / (N : ℝ) := by
  have hp : 0 < N := (Nat.zero_lt_succ j).trans_le hj
  have hp' : 0 < (N : ℝ) := by exact_mod_cast hp
  change |(gridRad N (j + 1) hj).val - (gridRad N j (Nat.le_of_succ_le hj)).val| = _
  simp only [gridRad, hp.ne', if_false, Nat.cast_add, Nat.cast_one]
  rw [← sub_div]
  ring_nf
  exact abs_of_nonneg (inv_nonneg.mpr hp'.le)

private lemma uniform_close_prod {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Y] (F : X × Y → Z) (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x x' : X) (y y' : Y), dist x x' < δ → dist y y' < δ →
      dist (F (x, y)) (F (x', y')) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  refine ⟨δ, hδ, fun x x' y y' hx hy => h ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hx hy

private lemma const_ballExtension {n : ℕ} {V : Type u} (T : SphereTriangulation n)
    {C : PreAbstractSimplicialComplex V} {f : T.Vertex → V} {v : V}
    (hv : {v} ∈ C.faces) (hf : ∀ w, f w = v) :
    HasBallExtension T C f := by
  classical
  refine ⟨Option T.Vertex, inferInstance, cone T.complex, coneEmb _,
    coneHomeo T, fun _ => v, fun _ hs => cone_face hs, coneHomeo_boundary T, ?_, fun w => (hf w).symm⟩
  intro s hs
  have hn := ((cone T.complex).isRelLowerSet_faces hs).1
  have he : s.image (fun _ => v) = {v} := by
    ext w
    obtain ⟨a, ha⟩ := hn
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨a, ha, h.symm⟩⟩
  rwa [he]

set_option maxHeartbeats 2000000 in
private lemma hasBallExtension_of_continuousBallExtension {n : ℕ} {V : Type u}
    (T : SphereTriangulation n) {C : PreAbstractSimplicialComplex V} {f : T.Vertex → V}
    (h : ContinuousBallExtension T C f) : HasBallExtension T C f := by
  classical
  obtain ⟨F, hF, hcarry, hnonneg, hfinite, hboundary⟩ := h
  let o : UnitBall n := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hs (y : UnitBall n) (v : V) (hv : F y v ≠ 0) : {v} ∈ C.faces := by
    obtain ⟨s, hs, he⟩ := hcarry y
    exact (C.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr ((he v).mp hv))
      (Finset.singleton_nonempty _)
  let M := Fintype.card T.Vertex
  by_cases hM : M = 0
  · obtain ⟨s, hs', he⟩ := hcarry o
    obtain ⟨v, hv⟩ := (C.isRelLowerSet_faces hs').1
    haveI : IsEmpty T.Vertex := Fintype.card_eq_zero_iff.mp hM
    exact const_ballExtension T (hs o v ((he v).mpr hv)) (fun w => isEmptyElim w)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  let q := 1 - (M : ℝ)⁻¹
  have hq₀ : 0 ≤ q := by
    have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    dsimp [q]
    rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ hM', one_mul]
    exact hM₁
  have hq₁ : q < 1 := by dsimp [q]; linarith [inv_pos.mpr hM']
  letI : CompactSpace (UnitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨ε, hε, label, hlabel⟩ := stable_carries_labels F hF hcarry
  letI : CompactSpace (Realization T.complex) :=
    isCompact_iff_compactSpace.mp (realization_isCompact T.complex)
  obtain ⟨δ, hδ, hclose⟩ := uniform_close_prod
    (fun p : unitInterval × Realization T.complex => radialBall T p.1 p.2)
    (radialBall_continuous T) hε
  have hnear (r s : unitInterval) (x y : Realization T.complex)
      (hrs : dist r s < δ) (hxy : dist x y < δ) :
      F (radialBall T s y) (label (radialBall T r x)) ≠ 0 :=
    hlabel _ _ (hclose r s x y hrs hxy)
  have hzero (x : Realization T.complex) : radialBall T 0 x = o := by
    apply Subtype.ext
    rw [radialBall_val]
    exact zero_smul ℝ _
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt hδ
  let P := p + 1
  have hP : 0 < P := Nat.succ_pos p
  let L {d : ℝ} (R : MeshRefinement T.complex M d) (r : unitInterval) (w : R.Vertex) :=
    label (radialBall T r (R.homeo (realizationVertex R.complex w)))
  have gridFill (j : ℕ) (hj : j ≤ P) {d : ℝ}
      (R : MeshRefinement T.complex M d) (hd : 0 ≤ d) (hm : 2 * d < δ) :
      HasBallExtension (R.triangulation T) C (L R (gridRad P j hj)) := by
    induction j generalizing d with
    | zero =>
      rw [gridRad_zero]
      refine const_ballExtension (R.triangulation T) (hs o (label o) (hlabel o o (by simpa))) ?_
      intro w
      dsimp [L]
      rw [hzero]
    | succ j ih =>
      let R' := R.step hd
      have hd' : 0 ≤ q * d := mul_nonneg hq₀ hd
      have hm' : 2 * (q * d) < δ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hq₁.le) hd]
      let r := gridRad P (j + 1) hj
      let s := gridRad P j (Nat.le_of_succ_le hj)
      let g : R.Vertex ⊕ FaceVertex R.complex → V := Sum.elim (L R r) (L R' s)
      have hg : IsSimplicialMap (collar R.complex) C g := by
        apply simplicial_of_carries_stars (fun y => F (radialBall T r (R.homeo (collarProjection y))))
          g (fun _ => hcarry _)
        rintro y (w | t) hy
        · apply hnear r r
          · simpa
          · exact (R.star_le hd _ _ (collarProjection_outer_star y hy)).trans_lt (by linarith)
        · apply hnear s r
          · rw [dist_comm]
            exact (gridRad_step hj).trans_lt (by simpa [P, Nat.cast_add] using hp)
          · exact (R.collar_inner_le hd y t hy).trans_lt hm
      have h := ih (Nat.le_of_succ_le hj) R' hd' hm'
      exact collar_ballExtension (R.triangulation T) g hg h
  let BStar {d : ℝ} (R : MeshRefinement T.complex M d) (g : R.Vertex → V) :=
    ∀ (x : Realization R.complex) (w : R.Vertex), x.val w ≠ 0 →
      F (radialBall T 1 (R.homeo x)) (g w) ≠ 0
  have propagate (m : ℕ) {d : ℝ} (R : MeshRefinement T.complex M d)
      (hd : 0 ≤ d) (g : R.Vertex → V) (hg : BStar R g) (hm : 2 * (q ^ m * d) < δ) :
      HasBallExtension (R.triangulation T) C g := by
    induction m generalizing d with
    | zero =>
      simp only [pow_zero, one_mul] at hm
      let R' := R.step hd
      have hd' : 0 ≤ q * d := mul_nonneg hq₀ hd
      have hm' : 2 * (q * d) < δ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hq₁.le) hd]
      let g' : R.Vertex ⊕ FaceVertex R.complex → V := Sum.elim g (L R' 1)
      have hsimp : IsSimplicialMap (collar R.complex) C g' := by
        apply simplicial_of_carries_stars (fun y => F (radialBall T 1 (R.homeo (collarProjection y))))
          g' (fun _ => hcarry _)
        rintro y (w | t) hy
        · exact hg _ _ (collarProjection_outer_star y hy)
        · apply hnear 1 1
          · simpa
          · exact (R.collar_inner_le hd y t hy).trans_lt hm
      have h := gridFill P le_rfl R' hd' hm'
      rw [gridRad_self hP] at h
      exact collar_ballExtension (R.triangulation T) g' hsimp h
    | succ m ih =>
      let R' := R.step hd
      have hd' : 0 ≤ q * d := mul_nonneg hq₀ hd
      have hm' : 2 * (q ^ m * (q * d)) < δ := by
        rw [← mul_assoc (q ^ m) q d, ← pow_succ]
        exact hm
      let v (s : FaceVertex R.complex) := (R.complex.isRelLowerSet_faces s.property).1.choose
      have hv (s : FaceVertex R.complex) : v s ∈ s.val :=
        (R.complex.isRelLowerSet_faces s.property).1.choose_spec
      have hg' : BStar R' (g ∘ v) := by
        intro x s hxs
        exact hg (subdivisionHomeo R.complex x) (v s) (subdivision_star x hxs (hv s))
      have h := ih R' hd' (g ∘ v) hg' hm'
      have hgS : IsSimplicialMap R.complex C g :=
        simplicial_of_carries_stars (fun x => F (radialBall T 1 (R.homeo x))) g
          (fun _ => hcarry _) hg
      exact collar_ballExtension (R.triangulation T) (Sum.elim g (g ∘ v))
        (collar_simplicial_labels g hgS v hv) h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) hq₁
  let R := MeshRefinement.base T.complex
  have hf : BStar R f := by
    intro x w hw
    change F (radialBall T 1 x) (f w) ≠ 0
    have hx : radialBall T 1 x =
        ⟨(T.homeo x).val, Metric.sphere_subset_closedBall (T.homeo x).property⟩ := by
      exact Subtype.ext ((radialBall_val T 1 x).trans (one_smul ℝ _))
    rw [hx, hboundary x]
    exact (coordinateMap_ne_zero x.property.1.1).mpr ⟨w, rfl, hw⟩
  have h := propagate m R (by norm_num) f hf (by linarith)
  exact h

open scoped BigOperators

private def simplexBoundary (W : Type) [Fintype W] (hW : 1 < Fintype.card W) :
    AbstractSimplicialComplex W where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hn⟩
    refine ⟨hs, fun t hst ht => ⟨ht, ?_⟩⟩
    rintro rfl
    exact hn (Finset.Subset.antisymm (Finset.subset_univ _) hst)
  singleton_mem := by
    intro w
    refine ⟨Finset.singleton_nonempty _, fun h => ?_⟩
    have hc := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega

private lemma simplexBoundary_iff {W : Type} [Fintype W] (hW : 1 < Fintype.card W)
    {x : W → ℝ} (hx : x ∈ stdSimplex ℝ W) :
    (∃ s ∈ (simplexBoundary W hW).faces, ∀ w, x w ≠ 0 → w ∈ s) ↔ ∃ w, x w = 0 := by
  classical
  constructor
  · rintro ⟨s, hs, hxs⟩
    have hn : ∃ w, w ∉ s := by
      by_contra! h
      exact hs.2 (Finset.eq_univ_of_forall h)
    obtain ⟨w, hw⟩ := hn
    exact ⟨w, by by_contra h; exact hw (hxs w h)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := support_nonempty hx
    have hne : v ≠ w := fun he => hv (he.symm ▸ hw)
    refine ⟨Finset.univ.erase w, ⟨⟨v, by simp [hne]⟩, ?_⟩, ?_⟩
    · intro he
      have hmem : w ∈ Finset.univ.erase w := by rw [he]; exact Finset.mem_univ _
      exact Finset.notMem_erase w _ hmem
    · intro u hu
      have hne' : u ≠ w := fun he => hu (he.symm ▸ hw)
      simp [hne']

private lemma simplexBoundary_size {W : Type} [Fintype W] (hW : 1 < Fintype.card W)
    {s : Finset W} (hs : s ∈ (simplexBoundary W hW).faces) :
    s.card < Fintype.card W := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hs.2⟩

private lemma card_option_fin_gt_one {n : ℕ} (hn : 0 < n) :
    1 < Fintype.card (Option (Fin n)) := by
  simpa [Fintype.card_option] using hn

private noncomputable def simplexCentroid (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma simplexCentroid_pos (n : ℕ) : 0 < simplexCentroid n := by
  unfold simplexCentroid
  positivity

private lemma simplexCentroid_sum (n : ℕ) :
    ∑ _ : Option (Fin n), simplexCentroid n = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, simplexCentroid]
  exact mul_inv_cancel₀ (by positivity)

private noncomputable def simplexShift {n : ℕ} (x : Option (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x (some i) - simplexCentroid n)

private noncomputable def simplexExtend {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Option (Fin n) → ℝ :=
  fun i => i.elim (-(∑ k : Fin n, v k)) (fun k => v k)

private lemma simplexExtend_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, simplexExtend v i = 0 := by
  simp [Fintype.sum_option, simplexExtend]

private lemma simplexExtend_smul {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Option (Fin n)) :
    simplexExtend (r • v) i = r * simplexExtend v i := by
  cases i with
  | none =>
    change -(∑ k : Fin n, r * v k) = r * (-(∑ k : Fin n, v k))
    rw [← Finset.mul_sum, mul_neg]
  | some i => rfl

private lemma simplexShift_back {n : ℕ} {x : Option (Fin n) → ℝ}
    (hx : x ∈ stdSimplex ℝ (Option (Fin n))) (i : Option (Fin n)) :
    x i = simplexCentroid n + simplexExtend (simplexShift x) i := by
  cases i with
  | some i =>
    change x (some i) = simplexCentroid n + (x (some i) - simplexCentroid n)
    ring
  | none =>
    have h := hx.2
    have h' := simplexCentroid_sum n
    rw [Fintype.sum_option] at h h'
    change x none = simplexCentroid n + -(∑ k : Fin n, (x (some k) - simplexCentroid n))
    rw [Finset.sum_sub_distrib]
    linarith

private lemma simplexShift_ne_zero {n : ℕ} (hn : 0 < n)
    (x : Realization (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn))) :
    simplexShift x.val ≠ 0 := by
  obtain ⟨i, hi⟩ := (simplexBoundary_iff _ x.property.1).mp x.property.2
  intro hzero
  have he := simplexShift_back x.property.1 i
  rw [hi, hzero] at he
  have hz : simplexExtend (0 : EuclideanSpace ℝ (Fin n)) i = 0 := by
    cases i <;> simp [simplexExtend]
  rw [hz, add_zero] at he
  exact (simplexCentroid_pos n).ne' he.symm

private noncomputable def simplexSphereMap {n : ℕ} (hn : 0 < n)
    (x : Realization (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖simplexShift x.val‖⁻¹ • simplexShift x.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (simplexShift_ne_zero hn x))⟩

private lemma simplexSphereMap_continuous {n : ℕ} (hn : 0 < n) :
    Continuous (simplexSphereMap hn) := by
  have h : Continuous (fun x : Realization
      (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn)) => simplexShift x.val) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    exact continuous_pi fun i => ((continuous_apply _).comp continuous_subtype_val).sub continuous_const
  exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (simplexShift_ne_zero hn x))).smul h).subtype_mk _

private lemma simplexSphereMap_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (simplexSphereMap hn) := by
  intro x y h
  let X := simplexShift x.val
  let Y := simplexShift y.val
  let r := ‖Y‖ / ‖X‖
  have hX : 0 < ‖X‖ := norm_pos_iff.mpr (simplexShift_ne_zero hn x)
  have hY : 0 < ‖Y‖ := norm_pos_iff.mpr (simplexShift_ne_zero hn y)
  have h' : ‖X‖⁻¹ • X = ‖Y‖⁻¹ • Y := congrArg Subtype.val h
  have he : Y = r • X := by
    calc
      Y = ‖Y‖ • (‖Y‖⁻¹ • Y) := by rw [smul_smul, mul_inv_cancel₀ hY.ne', one_smul]
      _ = r • X := by rw [← h', smul_smul]; rfl
  have hrel (i : Option (Fin n)) :
      y.val i = simplexCentroid n * (1 - r) + r * x.val i := by
    rw [simplexShift_back y.property.1 i]
    change simplexCentroid n + simplexExtend Y i = _
    rw [he, simplexExtend_smul]
    have hx := simplexShift_back x.property.1 i
    change x.val i = simplexCentroid n + simplexExtend X i at hx
    rw [hx]
    ring
  obtain ⟨i, hi⟩ := (simplexBoundary_iff _ x.property.1).mp x.property.2
  obtain ⟨j, hj⟩ := (simplexBoundary_iff _ y.property.1).mp y.property.2
  have hi' := hrel i
  have hj' := hrel j
  rw [hi, mul_zero, add_zero] at hi'
  rw [hj] at hj'
  have hz : simplexCentroid n * (1 - r) = 0 := by
    apply le_antisymm
    · linarith [mul_nonneg (div_nonneg hY.le hX.le) (x.property.1.1 j)]
    · exact hi' ▸ y.property.1.1 i
  have hr : r = 1 := by
    rcases mul_eq_zero.mp hz with ha | ha
    · exact ((simplexCentroid_pos n).ne' ha).elim
    · linarith
  apply Subtype.ext
  funext i
  simpa [hr] using (hrel i).symm

private lemma simplexSphereMap_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (simplexSphereMap hn) := by
  classical
  intro z
  let f := simplexExtend z.val
  let S : Finset (Option (Fin n)) := Finset.univ
  have hS : S.Nonempty := ⟨none, Finset.mem_univ _⟩
  let m : ℝ := S.sup' hS (fun i => -f i)
  have hm (i : Option (Fin n)) : -f i ≤ m := Finset.le_sup' (fun i => -f i) (Finset.mem_univ i)
  have hmpos : 0 < m := by
    by_contra! hn'
    have hnonneg : ∀ i, 0 ≤ f i := fun i => by linarith [hm i]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp (simplexExtend_sum z.val)
    have hz' : z.val = 0 := by
      ext i
      exact hz (some i) (Finset.mem_univ _)
    have he := sphere_norm z
    rw [hz', norm_zero] at he
    norm_num at he
  let r := simplexCentroid n / m
  have hr : 0 < r := div_pos (simplexCentroid_pos n) hmpos
  have he : r * m = simplexCentroid n := div_mul_cancel₀ _ hmpos.ne'
  let x (i : Option (Fin n)) := simplexCentroid n + r * f i
  have hx : x ∈ stdSimplex ℝ (Option (Fin n)) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [x]
      linarith [mul_le_mul_of_nonneg_left (hm i) hr.le]
    · simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum,
        simplexCentroid_sum, simplexExtend_sum (n := n) z.val, mul_zero, add_zero, f]
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hS (fun i => -f i)
  have hx0 : x i = 0 := by
    change m = -f i at hi'
    dsimp [x]
    rw [hi', mul_neg] at he
    linarith
  refine ⟨⟨x, hx, (simplexBoundary_iff _ hx).mpr ⟨i, hx0⟩⟩, Subtype.ext ?_⟩
  have hshift : simplexShift x = r • z.val := by
    ext i
    change simplexCentroid n + r * z.val i - simplexCentroid n = r * z.val i
    ring
  change ‖simplexShift x‖⁻¹ • simplexShift x = z.val
  rw [hshift, norm_smul, Real.norm_of_nonneg hr.le, sphere_norm, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

private noncomputable def simplexSphere {n : ℕ} (hn : 0 < n) : SphereTriangulation n := by
  let K := simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn)
  letI : CompactSpace (Realization K) := isCompact_iff_compactSpace.mp (realization_isCompact K)
  let e := Equiv.ofBijective (simplexSphereMap hn)
    ⟨simplexSphereMap_injective hn, simplexSphereMap_surjective hn⟩
  exact ⟨Option (Fin n), K, (show Continuous e from simplexSphereMap_continuous hn).homeoOfEquivCompactToT2⟩

private lemma simplexSphere_faceSize {n : ℕ} (hn : 0 < n) :
    FaceSizeLE (simplexSphere hn).complex n := by
  intro s hs
  have h := simplexBoundary_size (card_option_fin_gt_one hn) hs
  have he : Fintype.card (Option (Fin n)) = n + 1 := by simp
  rw [he] at h
  apply Nat.le_of_lt_succ
  exact h

open scoped BigOperators

private lemma simplexCone_zero {W : Type} [Fintype W] (hW : 1 < Fintype.card W)
    (y : Realization (cone (simplexBoundary W hW))) : ∃ w : W, y.val (some w) = 0 := by
  classical
  by_contra! hy
  let s := coordSupport y.val
  have h := support_mem_faces (cone (simplexBoundary W hW)) y
  have hu : coneBaseFace s = Finset.univ := by
    ext w
    exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_coneBaseFace.mpr (mem_coordSupport.mpr (hy w))⟩
  have hne : (coneBaseFace s).Nonempty := by
    rw [hu, Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  exact (h.2 hne).2 hu

private noncomputable def simplexConeMap {n : ℕ} (hn : 0 < n)
    (y : Realization (cone (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn)))) :
    stdSimplex ℝ (Option (Fin n)) := by
  let x : Option (Fin n) → ℝ := fun w => y.val (some w) + y.val none * simplexCentroid n
  refine ⟨x, fun w => add_nonneg (y.property.1.1 _) (mul_nonneg (y.property.1.1 _) (simplexCentroid_pos n).le), ?_⟩
  have h := y.property.1.2
  rw [Fintype.sum_option] at h
  simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, simplexCentroid_sum, mul_one]
  exact (add_comm _ _).trans h

private lemma simplexConeMap_continuous {n : ℕ} (hn : 0 < n) :
    Continuous (simplexConeMap hn) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun w => ((continuous_apply (some w)).comp continuous_subtype_val).add
    (((continuous_apply none).comp continuous_subtype_val).mul continuous_const)

private lemma simplexConeMap_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (simplexConeMap hn) := by
  intro x y h
  have he (w : Option (Fin n)) :
      x.val (some w) + x.val none * simplexCentroid n =
        y.val (some w) + y.val none * simplexCentroid n := congrFun (congrArg Subtype.val h) w
  obtain ⟨i, hi⟩ := simplexCone_zero (card_option_fin_gt_one hn) x
  obtain ⟨j, hj⟩ := simplexCone_zero (card_option_fin_gt_one hn) y
  have h₁ := he i
  have h₂ := he j
  rw [hi, zero_add] at h₁
  rw [hj, zero_add] at h₂
  have hnone : x.val none = y.val none := by
    apply (mul_left_inj' (simplexCentroid_pos n).ne').mp
    exact le_antisymm (by linarith [x.property.1.1 (some j)]) (by linarith [y.property.1.1 (some i)])
  apply Subtype.ext
  funext w
  cases w with
  | none => exact hnone
  | some w => exact add_right_cancel (by simpa only [hnone] using he w)

private lemma simplexConeMap_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (simplexConeMap hn) := by
  classical
  intro x
  let U := Finset.univ (α := Option (Fin n))
  have hU : U.Nonempty := ⟨none, Finset.mem_univ _⟩
  let m := U.inf' hU x.val
  have hm (i : Option (Fin n)) : m ≤ x.val i := Finset.inf'_le x.val (Finset.mem_univ i)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hU x.val
  change m = x.val j at hmin
  let r := m / simplexCentroid n
  have hr : 0 ≤ r := div_nonneg (hmin.symm ▸ x.property.1 j) (simplexCentroid_pos n).le
  have hre : r * simplexCentroid n = m := div_mul_cancel₀ _ (simplexCentroid_pos n).ne'
  let y : Option (Option (Fin n)) → ℝ := fun w => w.elim r (fun i => x.val i - m)
  have hy₀ : ∀ w, 0 ≤ y w := by
    rintro (_ | i)
    · exact hr
    · exact sub_nonneg.mpr (hm i)
  have hy₁ : ∑ w, y w = 1 := by
    rw [Fintype.sum_option]
    change r + (∑ i, (x.val i - m)) = 1
    simp only [Finset.sum_sub_distrib, x.property.2]
    have hsum : ∑ _ : Option (Fin n), m = r := by
      rw [← hre, ← Finset.mul_sum, simplexCentroid_sum, mul_one]
    rw [hsum]
    ring
  let s := Finset.univ.erase j
  let t := insert none (s.map (coneEmb _))
  have ht : t ∈ (cone (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn))).faces := by
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    have he : coneBaseFace t = s := by ext i; simp [s, t]
    rw [he]
    refine fun h => ⟨h, ?_⟩
    intro h'
    have hj' : j ∈ s := by rw [h']; exact Finset.mem_univ _
    exact Finset.notMem_erase j _ hj'
  have hy : ∀ w, y w ≠ 0 → w ∈ t := by
    intro w hw
    cases w with
    | none => simp [t]
    | some i =>
      have hne : i ≠ j := by
        rintro rfl
        exact hw (sub_eq_zero.mpr hmin.symm)
      simp [t, s, hne]
  refine ⟨⟨y, ⟨hy₀, hy₁⟩, t, ht, hy⟩, Subtype.ext ?_⟩
  funext w
  change x.val w - m + r * simplexCentroid n = x.val w
  rw [hre]
  ring

private noncomputable def simplexConeHomeo {n : ℕ} (hn : 0 < n) :
    Realization (cone (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn))) ≃ₜ stdSimplex ℝ (Option (Fin n)) := by
  letI : CompactSpace (Realization (cone (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn)))) :=
    isCompact_iff_compactSpace.mp (realization_isCompact _)
  let e := Equiv.ofBijective (simplexConeMap hn)
    ⟨simplexConeMap_injective hn, simplexConeMap_surjective hn⟩
  exact (show Continuous e from simplexConeMap_continuous hn).homeoOfEquivCompactToT2

private noncomputable def simplexBallHomeo {n : ℕ} (hn : 0 < n) :
    stdSimplex ℝ (Option (Fin n)) ≃ₜ UnitBall n :=
  (simplexConeHomeo hn).symm.trans (coneHomeo (simplexSphere hn))

private lemma simplexBallHomeo_boundary {n : ℕ} (hn : 0 < n)
    (x : Realization (simplexSphere hn).complex) :
    simplexBallHomeo hn ⟨x.val, x.property.1⟩ = radialBall (simplexSphere hn) 1 x := by
  have he : simplexConeHomeo hn (conePoint 1 x) = ⟨x.val, x.property.1⟩ := by
    apply Subtype.ext
    funext w
    change (1 : ℝ) * x.val w + (1 - 1 : ℝ) * simplexCentroid n = x.val w
    simp
  rw [← he]
  change coneHomeo (simplexSphere hn) ((simplexConeHomeo hn).symm
    (simplexConeHomeo hn (conePoint 1 x))) = radialBall (simplexSphere hn) 1 x
  rw [Homeomorph.symm_apply_apply]
  rfl

open scoped BigOperators

private lemma glue_ball_functions {n : ℕ} {X : Type u} [TopologicalSpace X]
    (T : SphereTriangulation n) (H : unitInterval × Realization T.complex → X)
    (G : UnitBall n → X) (hH : Continuous H) (hG : Continuous G)
    (he : ∀ x : Realization T.complex, H (1, x) = G (radialBall T 1 x)) :
    ∃ F : UnitBall n → X, Continuous F ∧
      (∀ p, F (shellBall T p) = H p) ∧ (∀ z, F (halfBall z) = G z) ∧
      (∀ z, (∃ p, z = shellBall T p) ∨ (∃ y, z = halfBall y)) := by
  let q := Sum.elim (shellBall T) halfBall
  let f := Sum.elim H G
  have hq := shell_half_surjective T
  have hconst (p p' : (unitInterval × Realization T.complex) ⊕ UnitBall n)
      (h : q p = q p') : f p = f p' := by
    have cross (p : unitInterval × Realization T.complex) (z : UnitBall n)
        (h : shellBall T p = halfBall z) : H p = G z := by
      obtain ⟨ht, hz⟩ := (shellBall_eq_halfBall_iff T p z).mp h
      have hrad : z = radialBall T 1 p.2 := by
        apply Subtype.ext
        exact hz.trans ((radialBall_val T 1 p.2).trans (one_smul ℝ _)).symm
      rw [hrad, ← he]
      exact congrArg H (Prod.ext ht rfl)
    cases p with
    | inl x =>
      cases p' with
      | inl y => exact congrArg H ((shellBall_injective T) h)
      | inr y => exact cross x y h
    | inr x =>
      cases p' with
      | inl y => exact (cross y x h.symm).symm
      | inr y => exact congrArg G (halfBall_injective h)
  let F := f ∘ Function.surjInv hq
  have hF (p : (unitInterval × Realization T.complex) ⊕ UnitBall n) : F (q p) = f p :=
    hconst _ _ (Function.surjInv_eq hq (q p))
  letI : CompactSpace (Realization T.complex) :=
    isCompact_iff_compactSpace.mp (realization_isCompact T.complex)
  letI : CompactSpace (UnitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hqc : Continuous q := continuous_sum_dom.mpr ⟨shellBall_continuous T, halfBall_continuous⟩
  have hfc : Continuous f := continuous_sum_dom.mpr ⟨hH, hG⟩
  refine ⟨F, (Topology.IsQuotientMap.of_surjective_continuous hq hqc).continuous_iff.mpr
    (hfc.congr (fun p => (hF p).symm)), (fun p => hF (Sum.inl p)), (fun y => hF (Sum.inr y)), ?_⟩
  intro z
  obtain ⟨x | y, rfl⟩ := hq z
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

private def ContinuousFilling {n : ℕ} {V : Type u} (T : SphereTriangulation n)
    (C : PreAbstractSimplicialComplex V) (F : Realization T.complex → V → ℝ) : Prop :=
  ∃ G : UnitBall n → V → ℝ,
    Continuous G ∧ (∀ y, Carries C (G y)) ∧ (∀ y v, 0 ≤ G y v) ∧
    (∃ A : Finset V, ∀ y v, v ∉ A → G y v = 0) ∧
    (∀ x : Realization T.complex, G (radialBall T 1 x) = F x)

private lemma radialBall_one {n : ℕ} (T : SphereTriangulation n) (x : Realization T.complex) :
    radialBall T 1 x = ⟨(T.homeo x).val, Metric.sphere_subset_closedBall (T.homeo x).property⟩ := by
  apply Subtype.ext
  rw [radialBall_val]
  exact one_smul ℝ _

private lemma continuousFilling_of_ballExtension {n : ℕ} {V : Type u}
    {T : SphereTriangulation n} {C : PreAbstractSimplicialComplex V} {f : T.Vertex → V}
    (h : HasBallExtension T C f) :
    ContinuousFilling T C (fun x => coordinateMap f x.val) := by
  obtain ⟨G, hG, hC, hnonneg, hfinite, hb⟩ := continuousBallExtension_of_hasBallExtension h
  exact ⟨G, hG, hC, hnonneg, hfinite, fun x => (congrArg G (radialBall_one T x)).trans (hb x)⟩

private lemma carries_blend {V : Type u} {C : PreAbstractSimplicialComplex V} {x y : V → ℝ}
    (t : unitInterval) (hx : Carries C x) (hy : Carries C y)
    (hx₀ : ∀ v, 0 ≤ x v) (hy₀ : ∀ v, 0 ≤ y v) (hsub : ∀ v, y v ≠ 0 → x v ≠ 0) :
    Carries C (fun v => (1 - t.val) * x v + t.val * y v) := by
  by_cases ht : t = 1
  · subst t
    simpa using hy
  obtain ⟨s, hs, he⟩ := hx
  refine ⟨s, hs, fun v => ?_⟩
  constructor
  · intro h
    by_contra hn
    have hzero : x v = 0 := by by_contra hc; exact hn ((he v).mp hc)
    have hzero' : y v = 0 := by by_contra hc; exact (hsub v hc) hzero
    exact h (by simp [hzero, hzero'])
  · intro hv
    have hpos : 0 < x v := lt_of_le_of_ne (hx₀ v) ((he v).mpr hv).symm
    have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
    exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hpos)
      (mul_nonneg t.property.1 (hy₀ v))).ne'

set_option maxHeartbeats 800000 in
private lemma continuousFilling_of_fine_simplicial {n : ℕ} {V : Type u}
    (T : SphereTriangulation n) {C : PreAbstractSimplicialComplex V}
    {N : ℕ} (hW : 0 < N) (hsize : FaceSizeLE T.complex N)
    (F : Realization T.complex → V → ℝ) (hF : Continuous F) (hC : ∀ x, Carries C (F x))
    (h₀ : ∀ x v, 0 ≤ F x v) (hA : ∃ A : Finset V, ∀ x v, v ∉ A → F x v = 0)
    (hfill : ∀ {d : ℝ} (R : MeshRefinement T.complex N d)
      (g : R.Vertex → V), IsSimplicialMap R.complex C g →
      ContinuousFilling (R.triangulation T) C (fun x => coordinateMap g x.val)) :
    ContinuousFilling T C F := by
  classical
  letI : CompactSpace (Realization T.complex) :=
    isCompact_iff_compactSpace.mp (realization_isCompact T.complex)
  obtain ⟨δ, hδ, label, hlabel⟩ := stable_carries_labels F hF hC
  let q : ℝ := N
  have hN : 0 < q := by dsimp [q]; exact_mod_cast hW
  have hN₁ : 1 ≤ q := by dsimp [q]; exact_mod_cast (Nat.succ_le_iff.mpr hW)
  have hq₀ : 0 ≤ 1 - q⁻¹ := by
    rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ hN, one_mul]
    exact hN₁
  have hq₁ : 1 - q⁻¹ < 1 := by linarith [inv_pos.mpr hN]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hq₁
  let R := meshRefinementAt T.complex hsize m
  let T' := R.triangulation T
  let g (w : R.Vertex) := label (R.homeo (realizationVertex R.complex w))
  have hstar (x : Realization R.complex) (w : R.Vertex) (hw : x.val w ≠ 0) :
      F (R.homeo x) (g w) ≠ 0 :=
    hlabel _ _ ((R.star_le (pow_nonneg hq₀ m) x w hw).trans_lt hm)
  have hg := simplicial_of_carries_stars (F ∘ R.homeo) g (fun _ => hC _) hstar
  obtain ⟨G, hG, hGC, hG₀, ⟨B, hB⟩, hGb⟩ := hfill R g hg
  obtain ⟨A, hA'⟩ := hA
  let H : unitInterval × Realization T'.complex → V → ℝ := fun p v =>
    (1 - p.1.val) * F (R.homeo p.2) v + p.1.val * coordinateMap g p.2.val v
  have hcmap (x : Realization R.complex) (v : V) : 0 ≤ coordinateMap g x.val v := by
    exact Finset.sum_nonneg fun w _ => x.property.1.1 w
  have hsub (x : Realization R.complex) (v : V) (hv : coordinateMap g x.val v ≠ 0) :
      F (R.homeo x) v ≠ 0 := by
    obtain ⟨w, rfl, hw⟩ := (coordinateMap_ne_zero x.property.1.1).mp hv
    exact hstar x w hw
  have hHC (p : unitInterval × Realization T'.complex) : Carries C (H p) :=
    carries_blend p.1 (hC _) (carries_coordinateMap hg p.2) (h₀ _) (hcmap _) (hsub _)
  have hH₀ (p : unitInterval × Realization T'.complex) (v : V) : 0 ≤ H p v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (h₀ _ v))
      (mul_nonneg p.1.property.1 (hcmap _ v))
  have hH : Continuous (H : unitInterval × Realization R.complex → V → ℝ) := by
    have ht : Continuous (fun p : unitInterval × Realization R.complex => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hFx : Continuous (fun p : unitInterval × Realization R.complex => F (R.homeo p.2)) :=
      hF.comp (R.homeo.continuous.comp continuous_snd)
    have hGx : Continuous (fun p : unitInterval × Realization R.complex => coordinateMap g p.2.val) :=
      (coordinateMap_continuous g).comp (continuous_subtype_val.comp continuous_snd)
    apply continuous_pi
    intro v
    exact ((continuous_const.sub ht).mul ((continuous_apply v).comp hFx)).add
      (ht.mul ((continuous_apply v).comp hGx))
  have hHf : ∀ x : Realization T'.complex, H (1, x) = G (radialBall T' 1 x) := by
    intro x
    rw [hGb]
    funext v
    simp [H]
  obtain ⟨E, hE, hE₁, hE₂, hEs⟩ := glue_ball_functions T' H G hH hG hHf
  refine ⟨E, hE, ?_, ?_, ⟨A ∪ (B ∪ Finset.univ.image g), ?_⟩, ?_⟩
  · intro y
    rcases hEs y with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · rw [hE₁]
      exact hHC p
    · rw [hE₂]
      exact hGC z
  · intro y v
    rcases hEs y with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · rw [hE₁]
      exact hH₀ p v
    · rw [hE₂]
      exact hG₀ z v
  · intro y v hv
    simp only [Finset.mem_union, not_or] at hv
    rcases hEs y with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · rw [hE₁]
      have hz : coordinateMap g p.2.val v = 0 := by
        by_contra hn
        obtain ⟨w, hw, _⟩ := (coordinateMap_ne_zero p.2.property.1.1).mp hn
        exact hv.2.2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩)
      simp [H, hA' _ _ hv.1, hz]
    · rw [hE₂]
      exact hB _ _ hv.2.1
  · intro x
    let x' : Realization T'.complex := R.homeo.symm x
    have he : radialBall T 1 x = shellBall T' (0, x') := by
      apply Subtype.ext
      rw [shellBall, radialBall_val, radialBall_val]
      change (1 : ℝ) • (T.homeo x).val = (1 - 0 / 2 : ℝ) • (T.homeo (R.homeo x')).val
      simp [x']
    rw [he, hE₁]
    funext v
    simp [H, x']

open scoped BigOperators

private def facePoints {W : Type} [Fintype W] (s : Finset W) : Set (W → ℝ) :=
  {x | x ∈ stdSimplex ℝ W ∧ ∀ w ∉ s, x w = 0}

private def faceRim {W : Type} [Fintype W] (s : Finset W) : Set (W → ℝ) :=
  {x | x ∈ facePoints s ∧ ∃ w ∈ s, x w = 0}

private lemma facePoints_closed {W : Type} [Fintype W] (s : Finset W) :
    IsClosed (facePoints s) := by
  have he : facePoints s = stdSimplex ℝ W ∩ ⋂ w ∈ {w | w ∉ s}, {x | x w = 0} := by
    ext x
    simp [facePoints]
  rw [he]
  exact (isClosed_stdSimplex ℝ W).inter
    (isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq (continuous_apply w) continuous_const)

private lemma facePoints_mono {W : Type} [Fintype W] {s t : Finset W} (h : s ⊆ t) :
    facePoints s ⊆ facePoints t :=
  fun _ hx => ⟨hx.1, fun w hw => hx.2 w (fun hs => hw (h hs))⟩

private lemma facePoints_support {W : Type} [Fintype W] {s : Finset W} {x : W → ℝ} :
    x ∈ facePoints s ↔ x ∈ stdSimplex ℝ W ∧ coordSupport x ⊆ s := by
  constructor
  · exact fun hx => ⟨hx.1, fun w hw => by by_contra hn; exact (mem_coordSupport.mp hw) (hx.2 w hn)⟩
  · exact fun hx => ⟨hx.1, fun w hw => by by_contra hn; exact hw (hx.2 (mem_coordSupport.mpr hn))⟩

private lemma faceRim_support {W : Type} [Fintype W] {s : Finset W} {x : W → ℝ} :
    x ∈ faceRim s ↔ x ∈ stdSimplex ℝ W ∧ coordSupport x ⊂ s := by
  classical
  constructor
  · rintro ⟨hx, w, hw, hz⟩
    exact ⟨hx.1, Finset.ssubset_iff_subset_ne.mpr
      ⟨(facePoints_support.mp hx).2, fun h => (mem_coordSupport.mp (h.symm ▸ hw)) hz⟩⟩
  · rintro ⟨hx, hs⟩
    obtain ⟨w, hw, hn⟩ : ∃ w ∈ s, w ∉ coordSupport x := by
      by_contra! h
      exact (Finset.ssubset_iff_subset_ne.mp hs).2
        (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hs).1 h)
    exact ⟨facePoints_support.mpr ⟨hx, (Finset.ssubset_iff_subset_ne.mp hs).1⟩,
      w, hw, by by_contra h; exact hn (mem_coordSupport.mpr h)⟩

private lemma exists_face_homeo {A W : Type} [Fintype A] [Fintype W] {s : Finset W}
    (j : A ↪ W) (hj : ∀ w : W, w ∈ Set.range j ↔ w ∈ s) :
    ∃ e : stdSimplex ℝ A ≃ₜ facePoints s, ∀ (x : stdSimplex ℝ A) (a : A), (e x).val (j a) = x.val a := by
  classical
  let f (x : stdSimplex ℝ A) : facePoints s :=
    ⟨coordinateMap j x.val, ⟨⟨fun _ => Finset.sum_nonneg (fun a _ => x.property.1 a),
      (Finset.sum_fiberwise Finset.univ j x.val).trans x.property.2⟩,
      fun w hw => coordinateMap_off_image x.val (fun h => hw ((hj w).mp h))⟩⟩
  have hf : Continuous f := ((coordinateMap_continuous j).comp continuous_subtype_val).subtype_mk _
  have hval (x : stdSimplex ℝ A) (a : A) : (f x).val (j a) = x.val a :=
    coordinateMap_at_image j.injective x.val a
  have hfi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext a
    exact (hval x a).symm.trans ((congrArg (fun z : facePoints s => z.val (j a)) h).trans (hval y a))
  have hfs : Function.Surjective f := by
    intro y
    let x : stdSimplex ℝ A := ⟨fun a => y.val (j a), fun _ => y.property.1.1 _, by
      rw [← Finset.sum_map, Finset.sum_subset (Finset.subset_univ _)]
      · exact y.property.1.2
      · intro w _ hw
        apply y.property.2
        intro hs
        obtain ⟨a, rfl⟩ := (hj w).mpr hs
        exact hw (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩
    refine ⟨x, Subtype.ext ?_⟩
    funext w
    by_cases hw : w ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hw
      exact hval x a
    · exact (f x).property.2 w (fun h => hw ((hj w).mpr h)) |>.trans
        (y.property.2 w (fun h => hw ((hj w).mpr h))).symm
  letI : CompactSpace (stdSimplex ℝ A) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ A)
  let e := Equiv.ofBijective f ⟨hfi, hfs⟩
  exact ⟨(show Continuous e from hf).homeoOfEquivCompactToT2, hval⟩

set_option maxHeartbeats 1000000 in
private lemma extend_faceRim {W : Type} [Fintype W] {V : Type u}
    {s : Finset W} (hs : 1 < s.card) {C : PreAbstractSimplicialComplex V}
    (hC : IsKConnected C ((s.card : ℤ) - 2)) (F : (W → ℝ) → V → ℝ)
    (hF : ContinuousOn F (faceRim s)) (hCF : ∀ x ∈ faceRim s, Carries C (F x))
    (h₀ : ∀ x ∈ faceRim s, ∀ v, 0 ≤ F x v)
    (hA : ∃ A : Finset V, ∀ x ∈ faceRim s, ∀ v ∉ A, F x v = 0) :
    ∃ G : (W → ℝ) → V → ℝ, ContinuousOn G (facePoints s) ∧
      (∀ x ∈ facePoints s, Carries C (G x)) ∧ (∀ x ∈ facePoints s, ∀ v, 0 ≤ G x v) ∧
      (∃ A : Finset V, ∀ x ∈ facePoints s, ∀ v ∉ A, G x v = 0) ∧
      Set.EqOn G F (faceRim s) := by
  classical
  let n := s.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : (n : ℤ) = (s.card : ℤ) - 1 := by dsimp [n]; omega
  let T := simplexSphere hn
  let A := Option (Fin n)
  have hcard : Fintype.card A = Fintype.card {w // w ∈ s} := by
    simp only [A, Fintype.card_option, Fintype.card_fin, Fintype.card_coe, n]
    omega
  let j₀ := Fintype.equivOfCardEq hcard
  let j : A ↪ W := j₀.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hj (w : W) : w ∈ Set.range j ↔ w ∈ s := by
    constructor
    · rintro ⟨a, rfl⟩
      exact (j₀ a).property
    · intro hw
      exact ⟨j₀.symm ⟨w, hw⟩, congrArg Subtype.val (j₀.apply_symm_apply _)⟩
  obtain ⟨e, he⟩ := exists_face_homeo j hj
  let B (x : Realization T.complex) : W → ℝ := (e ⟨x.val, x.property.1⟩).val
  have hB (x : Realization T.complex) : B x ∈ faceRim s := by
    let x' : Realization (simplexBoundary (Option (Fin n)) (card_option_fin_gt_one hn)) := x
    obtain ⟨a, ha⟩ := (simplexBoundary_iff (card_option_fin_gt_one hn) x'.property.1).mp x'.property.2
    exact ⟨(e ⟨x.val, x.property.1⟩).property, j a, (hj _).mp ⟨a, rfl⟩, (he _ a).trans ha⟩
  have hBc : Continuous B := continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hF' : Continuous (F ∘ B) := hF.comp_continuous hBc hB
  obtain ⟨E, hE, hEC, hE₀, ⟨Efin, hEfin⟩, hEb⟩ :=
    continuousFilling_of_fine_simplicial T hn (simplexSphere_faceSize hn) (F ∘ B)
      hF' (fun x => hCF _ (hB x)) (fun x v => h₀ _ (hB x) v)
      (by obtain ⟨Bfin, hBfin⟩ := hA; exact ⟨Bfin, fun x v hv => hBfin _ (hB x) v hv⟩)
      (by
        intro d R g hg
        have h := hC ((n : ℤ) - 1) (by omega) (by omega)
        rw [sub_add_cancel, Int.toNat_natCast] at h
        exact continuousFilling_of_ballExtension (h (R.triangulation T) g hg))
  let H := E ∘ simplexBallHomeo hn ∘ e.symm
  let G := fun x : W → ℝ => if h : x ∈ facePoints s then H ⟨x, h⟩ else 0
  have hG (x : facePoints s) : G x.val = H x := dif_pos x.property
  refine ⟨G, ?_, ?_, ?_, ⟨Efin, ?_⟩, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact (hE.comp ((simplexBallHomeo hn).continuous.comp e.symm.continuous)).congr (fun x => (hG x).symm)
  · intro x hx
    rw [hG ⟨x, hx⟩]
    exact hEC _
  · intro x hx v
    rw [hG ⟨x, hx⟩]
    exact hE₀ _ v
  · intro x hx v hv
    rw [hG ⟨x, hx⟩]
    exact hEfin _ v hv
  · rintro x ⟨hx, w, hw, hzero⟩
    let a := e.symm ⟨x, hx⟩
    obtain ⟨b, hb⟩ := (hj w).mpr hw
    have hb' : a.val b = 0 := by
      rw [← he a b, show e a = ⟨x, hx⟩ from e.apply_symm_apply _, hb]
      exact hzero
    let y : Realization T.complex := ⟨a.val, a.property, (simplexBoundary_iff (card_option_fin_gt_one hn) a.property).mpr ⟨b, hb'⟩⟩
    rw [hG ⟨x, hx⟩]
    change E (simplexBallHomeo hn ⟨y.val, y.property.1⟩) = F x
    rw [simplexBallHomeo_boundary hn y, hEb y]
    exact congrArg F (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))


private def familyPoints {W : Type} [Fintype W] (L : Finset (Finset W)) : Set (W → ℝ) :=
  ⋃ s ∈ (L : Set (Finset W)), facePoints s

private lemma mem_familyPoints {W : Type} [Fintype W] {L : Finset (Finset W)} {x : W → ℝ} :
    x ∈ familyPoints L ↔ ∃ s ∈ L, x ∈ facePoints s := by
  simp [familyPoints]

private lemma familyPoints_closed {W : Type} [Fintype W] (L : Finset (Finset W)) :
    IsClosed (familyPoints L) := by
  exact L.finite_toSet.isClosed_biUnion fun s _ => facePoints_closed s

private lemma familyPoints_mono {W : Type} [Fintype W] {L M : Finset (Finset W)} (h : L ⊆ M) :
    familyPoints L ⊆ familyPoints M := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_familyPoints.mp hx
  exact mem_familyPoints.mpr ⟨s, h hs, hxs⟩

private def IsFaceFamily {W : Type} (L : Finset (Finset W)) : Prop :=
  ∀ s ∈ L, ∀ t ⊆ s, t.Nonempty → t ∈ L

private lemma carries_mono {V : Type u} {C D : PreAbstractSimplicialComplex V}
    (h : C ≤ D) {a : V → ℝ} (ha : Carries C a) : Carries D a := by
  obtain ⟨s, hs, he⟩ := ha
  exact ⟨s, h hs, he⟩

set_option maxHeartbeats 1000000 in
private lemma extend_faceFamily {W : Type} [Fintype W] {V : Type u}
    (I L : Finset (Finset W)) (hI : IsFaceFamily I) (hL : IsFaceFamily L) (hIL : I ⊆ L)
    (Q : Finset W → PreAbstractSimplicialComplex V)
    (hQ : ∀ s ∈ L, ∀ t ∈ L, t ⊆ s → Q t ≤ Q s)
    (hconn : ∀ s ∈ L, s ∉ I → 1 < s.card ∧ IsKConnected (Q s) ((s.card : ℤ) - 2))
    (F : (W → ℝ) → V → ℝ) (hF : ContinuousOn F (familyPoints I))
    (hFC : ∀ s ∈ I, ∀ x ∈ facePoints s, Carries (Q s) (F x))
    (hF₀ : ∀ x ∈ familyPoints I, ∀ v, 0 ≤ F x v)
    (hFfin : ∃ A : Finset V, ∀ x ∈ familyPoints I, ∀ v ∉ A, F x v = 0) :
    ∃ G : (W → ℝ) → V → ℝ, ContinuousOn G (familyPoints L) ∧
      (∀ s ∈ L, ∀ x ∈ facePoints s, Carries (Q s) (G x)) ∧
      (∀ x ∈ familyPoints L, ∀ v, 0 ≤ G x v) ∧
      (∃ B : Finset V, ∀ x ∈ familyPoints L, ∀ v ∉ B, G x v = 0) ∧
      Set.EqOn G F (familyPoints I) := by
  classical
  induction L using Finset.strongInductionOn
  rename_i L ih
  by_cases he : L = I
  · subst L
    exact ⟨F, hF, hFC, hF₀, hFfin, fun _ _ => rfl⟩
  have hdiff : (L \ I).Nonempty := by
    obtain ⟨s, hs, hsI⟩ := Finset.not_subset.mp (fun h => he (Finset.Subset.antisymm h hIL))
    exact ⟨s, Finset.mem_sdiff.mpr ⟨hs, hsI⟩⟩
  obtain ⟨s, hs', hmax⟩ := (L \ I).exists_max_image Finset.card hdiff
  obtain ⟨hs, hsI⟩ := Finset.mem_sdiff.mp hs'
  let M := L.erase s
  have hML : M ⊆ L := Finset.erase_subset _ _
  have hmax' (t : Finset W) (ht : t ∈ M) : ¬ s ⊆ t := by
    intro hst
    have h := hconn s hs hsI
    have hsne := Finset.card_pos.mp (by omega : 0 < s.card)
    have htI : t ∉ I := fun hi => hsI (hI t hi s hst hsne)
    exact (Finset.mem_erase.mp ht).1
      (Finset.eq_of_subset_of_card_le hst (hmax t (Finset.mem_sdiff.mpr ⟨hML ht, htI⟩))).symm
  have hM : IsFaceFamily M := by
    intro t ht r hrt hr
    exact Finset.mem_erase.mpr
      ⟨fun he => hmax' t ht (he ▸ hrt), hL t (hML ht) r hrt hr⟩
  have hIM : I ⊆ M := fun t ht => Finset.mem_erase.mpr ⟨fun he => hsI (he ▸ ht), hIL ht⟩
  obtain ⟨G, hG, hGC, hG₀, ⟨A, hA⟩, hGI⟩ := ih M (Finset.erase_ssubset hs) hM hIM
    (fun t ht r hr => hQ t (hML ht) r (hML hr)) (fun t ht => hconn t (hML ht))
  have hrim (x : W → ℝ) (hx : x ∈ faceRim s) :
      ∃ t ∈ M, t ⊆ s ∧ x ∈ facePoints t := by
    obtain ⟨hx₀, hxs⟩ := faceRim_support.mp hx
    obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hxs
    obtain ⟨w, hw⟩ := support_nonempty hx₀
    exact ⟨coordSupport x, Finset.mem_erase.mpr
      ⟨hne, hL s hs _ hsub ⟨w, mem_coordSupport.mpr hw⟩⟩, hsub,
        facePoints_support.mpr ⟨hx₀, Finset.Subset.refl _⟩⟩
  have hrimM : faceRim s ⊆ familyPoints M := by
    intro x hx
    obtain ⟨t, ht, _, hxt⟩ := hrim x hx
    exact mem_familyPoints.mpr ⟨t, ht, hxt⟩
  have hcompat {x : W → ℝ} (hx : x ∈ familyPoints M) (hsx : x ∈ facePoints s) :
      x ∈ faceRim s := by
    obtain ⟨t, ht, hxt⟩ := mem_familyPoints.mp hx
    obtain ⟨hx₀, hxs⟩ := facePoints_support.mp hsx
    exact faceRim_support.mpr ⟨hx₀, Finset.ssubset_iff_subset_ne.mpr
      ⟨hxs, fun h => hmax' t ht (h ▸ (facePoints_support.mp hxt).2)⟩⟩
  obtain ⟨J, hJ, hJC, hJ₀, ⟨B, hB⟩, hJG⟩ :=
    extend_faceRim (hconn s hs hsI).1 (hconn s hs hsI).2 G (hG.mono hrimM)
      (fun x hx => by
        obtain ⟨t, ht, hts, hxt⟩ := hrim x hx
        exact carries_mono (hQ s hs t (hML ht) hts) (hGC t ht x hxt))
      (fun x hx => hG₀ x (hrimM hx)) ⟨A, fun x hx => hA x (hrimM hx)⟩
  let E : (W → ℝ) → V → ℝ := fun x => if x ∈ facePoints s then J x else G x
  have hEs : Set.EqOn E J (facePoints s) := fun _ hx => if_pos hx
  have hEM : Set.EqOn E G (familyPoints M) := by
    intro x hx
    by_cases hsx : x ∈ facePoints s
    · exact (hEs hsx).trans (hJG (hcompat hx hsx))
    · exact if_neg hsx
  have hunion : familyPoints L = facePoints s ∪ familyPoints M := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, hxt⟩ := mem_familyPoints.mp hx
      by_cases he : t = s
      · exact Or.inl (he ▸ hxt)
      · exact Or.inr (mem_familyPoints.mpr ⟨t, Finset.mem_erase.mpr ⟨he, ht⟩, hxt⟩)
    · rintro (hx | hx)
      · exact mem_familyPoints.mpr ⟨s, hs, hx⟩
      · exact familyPoints_mono hML hx
  refine ⟨E, ?_, ?_, ?_, ⟨A ∪ B, ?_⟩, ?_⟩
  · rw [hunion]
    exact (hJ.congr hEs).union_of_isClosed (hG.congr hEM) (facePoints_closed _) (familyPoints_closed _)
  · intro t ht x hx
    by_cases he : t = s
    · subst t
      rw [hEs hx]
      exact hJC x hx
    · have htM := Finset.mem_erase.mpr ⟨he, ht⟩
      rw [hEM (mem_familyPoints.mpr ⟨t, htM, hx⟩)]
      exact hGC t htM x hx
  · intro x hx v
    rw [hunion] at hx
    rcases hx with hx | hx
    · rw [hEs hx]; exact hJ₀ x hx v
    · rw [hEM hx]; exact hG₀ x hx v
  · intro x hx v hv
    rw [hunion] at hx
    rw [Finset.mem_union, not_or] at hv
    rcases hx with hx | hx
    · rw [hEs hx]; exact hB x hx v hv.2
    · rw [hEM hx]; exact hA x hx v hv.1
  · intro x hx
    have hxM := familyPoints_mono hIM hx
    exact (hEM hxM).trans (hGI hx)


private def IsMaximalFace {W : Type} (K : AbstractSimplicialComplex W) (s : Finset W) : Prop :=
  s ∈ K.faces ∧ ∀ t ∈ K.faces, s ⊆ t → t = s

private lemma exists_maximalFace {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {s : Finset W} (hs : s ∈ K.faces) :
    ∃ t, IsMaximalFace K t ∧ s ⊆ t := by
  classical
  let S := Finset.univ.filter fun t : Finset W => t ∈ K.faces ∧ s ⊆ t
  have hs' : s ∈ S := by simp [S, hs]
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image Finset.card ⟨s, hs'⟩
  have htm : t ∈ K.faces ∧ s ⊆ t := by simpa [S] using ht
  refine ⟨t, ⟨htm.1, ?_⟩, htm.2⟩
  intro r hr htr
  have hr' : r ∈ S := by simp [S, hr, htm.2.trans htr]
  exact (Finset.eq_of_subset_of_card_le htr (hmax r hr')).symm

private def FaceRequires {W : Type} [Fintype W] (K : AbstractSimplicialComplex W)
    (color : Finset W → Prop) (s : Finset (Option W)) : Prop :=
  coneBaseFace s = ∅ ∨ ∃ t, IsMaximalFace K t ∧ coneBaseFace s ⊆ t ∧ color t

private lemma coneBaseFace_mono {W : Type} [Fintype W] {s t : Finset (Option W)}
    (h : s ⊆ t) : coneBaseFace s ⊆ coneBaseFace t :=
  fun _ hw => mem_coneBaseFace.mpr (h (mem_coneBaseFace.mp hw))

private lemma FaceRequires.of_subset {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {color : Finset W → Prop} {s t : Finset (Option W)} (h : s ⊆ t) :
    FaceRequires K color t → FaceRequires K color s := by
  rintro (he | ⟨r, hr, htr, hc⟩)
  · exact Or.inl (Finset.Subset.antisymm (he ▸ coneBaseFace_mono h) (Finset.empty_subset _))
  · exact Or.inr ⟨r, hr, (coneBaseFace_mono h).trans htr, hc⟩

private lemma cone_card {W : Type} [Fintype W] {s : Finset (Option W)} (hs : none ∈ s) :
    s.card = (coneBaseFace s).card + 1 := by
  classical
  have he : s = insert none ((coneBaseFace s).map (coneEmb W)) := by
    ext w
    cases w with
    | none => simp [hs]
    | some w => simp
  nth_rw 1 [he]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

private lemma faceRequires_card_lt {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {N : ℕ} (hsize : FaceSizeLE K N) {color : Finset W → Prop} {s : Finset (Option W)}
    (hs : (coneBaseFace s).Nonempty)
    (hC : FaceRequires K color s) (hD : FaceRequires K (fun t => ¬ color t) s) :
    (coneBaseFace s).card < N := by
  rcases hC with he | ⟨a, ha, hsa, hca⟩
  · exact (hs.ne_empty he).elim
  rcases hD with he | ⟨b, hb, hsb, hcb⟩
  · exact (hs.ne_empty he).elim
  have hane : a ≠ b := fun h => hcb (h ▸ hca)
  by_contra! hge
  have ha' := Finset.eq_of_subset_of_card_le hsa ((hsize a ha.1).trans hge)
  have hb' := Finset.eq_of_subset_of_card_le hsb ((hsize b hb.1).trans hge)
  exact hane (ha'.symm.trans hb')

private noncomputable def coneCarrier {W : Type} [Fintype W] {V : Type u}
    (K : AbstractSimplicialComplex W) (C D : PreAbstractSimplicialComplex V)
    (color : Finset W → Prop) (s : Finset (Option W)) : PreAbstractSimplicialComplex V := by
  classical
  exact (if FaceRequires K color s then C else C ⊔ D) ⊓
    (if FaceRequires K (fun t => ¬ color t) s then D else C ⊔ D)

private lemma coneCarrier_antitone {W : Type} [Fintype W] {V : Type u}
    (K : AbstractSimplicialComplex W) (C D : PreAbstractSimplicialComplex V)
    (color : Finset W → Prop) {s t : Finset (Option W)} (hst : s ⊆ t) :
    coneCarrier K C D color s ≤ coneCarrier K C D color t := by
  classical
  unfold coneCarrier
  apply inf_le_inf
  · by_cases h : FaceRequires K color t
    · simp [h, FaceRequires.of_subset hst h]
    · rw [if_neg h]
      split <;> simp
  · by_cases h : FaceRequires K (fun r => ¬ color r) t
    · simp [h, FaceRequires.of_subset hst h]
    · rw [if_neg h]
      split <;> simp

private lemma coneCarrier_le_sup {W : Type} [Fintype W] {V : Type u}
    (K : AbstractSimplicialComplex W) (C D : PreAbstractSimplicialComplex V)
    (color : Finset W → Prop) (s : Finset (Option W)) :
    coneCarrier K C D color s ≤ C ⊔ D := by
  classical
  unfold coneCarrier
  exact inf_le_left.trans (by split <;> simp)

private def colorsC {W : Type} {V : Type u}
    (C : PreAbstractSimplicialComplex V) (g : W → V) (t : Finset W) : Prop := by
  classical
  exact t.image g ∈ C.faces

private lemma coneCarrier_conn {W : Type} [Fintype W] {V : Type u}
    {K : AbstractSimplicialComplex W} {C D : PreAbstractSimplicialComplex V} {N : ℕ}
    (hsize : FaceSizeLE K N) (g : W → V) (hg : IsSimplicialMap K (C ⊔ D) g)
    (hC : IsKConnected C ((N : ℤ) - 1)) (hD : IsKConnected D ((N : ℤ) - 1))
    (hI : IsKConnected (C ⊓ D) ((N : ℤ) - 2))
    {s : Finset (Option W)} (hs : s ∈ (cone K).faces) (h₁ : 1 < s.card) (h₂ : none ∈ s) :
    IsKConnected (coneCarrier K C D (colorsC C g) s) ((s.card : ℤ) - 2) := by
  classical
  have hc := cone_card h₂
  have hne : (coneBaseFace s).Nonempty := Finset.card_pos.mp (by omega)
  have hbound := hsize _ (hs.2 hne)
  obtain ⟨t, ht, hst⟩ := exists_maximalFace (hs.2 hne)
  let color := colorsC C g
  change IsKConnected (coneCarrier K C D color s) _
  have hreq : FaceRequires K color s ∨ FaceRequires K (fun t => ¬ color t) s := by
    by_cases h : color t
    · exact Or.inl (Or.inr ⟨t, ht, hst, h⟩)
    · exact Or.inr (Or.inr ⟨t, ht, hst, h⟩)
  have hmono {P : PreAbstractSimplicialComplex V} {a b : ℤ}
      (h : IsKConnected P b) (hab : a ≤ b) : IsKConnected P a :=
    fun i hi hib => h i hi (hib.trans hab)
  by_cases hCs : FaceRequires K color s <;>
    by_cases hDs : FaceRequires K (fun t => ¬ color t) s
  · have hlt := faceRequires_card_lt hsize hne hCs hDs
    simpa [coneCarrier, hCs, hDs] using hmono hI (by omega : (s.card : ℤ) - 2 ≤ (N : ℤ) - 2)
  · simpa [coneCarrier, hCs, hDs, inf_of_le_left (show C ≤ C ⊔ D from le_sup_left)] using
      hmono hC (by omega : (s.card : ℤ) - 2 ≤ (N : ℤ) - 1)
  · simpa [coneCarrier, hCs, hDs, inf_of_le_right (show D ≤ C ⊔ D from le_sup_right)] using
      hmono hD (by omega : (s.card : ℤ) - 2 ≤ (N : ℤ) - 1)
  · exact (hreq.elim hCs hDs).elim


private lemma facePoints_apex {W : Type} [Fintype W] {x : Option W → ℝ}
    (hx : x ∈ facePoints {none}) : x none = 1 := by
  classical
  have h := hx.1.2
  rw [Fintype.sum_option, Finset.sum_eq_zero (fun w _ => hx.2 (some w) (by simp)), add_zero] at h
  exact h

private lemma coneBaseFace_nonempty {W : Type} [Fintype W] {s : Finset (Option W)}
    (hs : s.Nonempty) (hnone : none ∉ s) : (coneBaseFace s).Nonempty := by
  obtain ⟨w, hw⟩ := hs
  cases w with
  | none => exact (hnone hw).elim
  | some w => exact ⟨w, mem_coneBaseFace.mpr hw⟩

private noncomputable def realizeBaseFace {W : Type} [Fintype W] {K : AbstractSimplicialComplex W}
    {s : Finset (Option W)} (hs : s ∈ (cone K).faces) (hnone : none ∉ s)
    {x : Option W → ℝ} (hx : x ∈ facePoints s) : Realization K := by
  let a := fun w : W => x (some w)
  refine ⟨a, ⟨fun w => hx.1.1 _, ?_⟩, coneBaseFace s, hs.2 (coneBaseFace_nonempty hs.1 hnone), ?_⟩
  · have hsum := hx.1.2
    rw [Fintype.sum_option, hx.2 none hnone, zero_add] at hsum
    exact hsum
  · intro w hw
    exact mem_coneBaseFace.mpr (by by_contra h; exact hw (hx.2 _ h))

private lemma carries_coordinateMap_of_face {W : Type} [Fintype W] {V : Type u} [DecidableEq V]
    {C : PreAbstractSimplicialComplex V} {g : W → V} {x : W → ℝ} {t : Finset W}
    (hx : x ∈ facePoints t) (ht : t.image g ∈ C.faces) :
    Carries C (coordinateMap g x) := by
  classical
  obtain ⟨w, hw⟩ := support_nonempty hx.1
  have hsub := (facePoints_support.mp hx).2
  refine ⟨(coordSupport x).image g, (C.isRelLowerSet_faces ht).2
    (Finset.image_subset_image hsub) (Finset.image_nonempty.mpr ⟨w, mem_coordSupport.mpr hw⟩), ?_⟩
  intro v
  rw [coordinateMap_ne_zero hx.1.1, Finset.mem_image]
  simp only [mem_coordSupport, and_comm]

set_option maxHeartbeats 1000000 in
private lemma filling_of_bounded_simplicial {n : ℕ} {V : Type u} (T : SphereTriangulation n)
    {C D : PreAbstractSimplicialComplex V}
    (hsize : FaceSizeLE T.complex n)
    (hC : IsKConnected C ((n : ℤ) - 1)) (hD : IsKConnected D ((n : ℤ) - 1))
    (hI : IsKConnected (C ⊓ D) ((n : ℤ) - 2)) {v : V} (hv : {v} ∈ (C ⊓ D).faces)
    (g : T.Vertex → V) (hg : IsSimplicialMap T.complex (C ⊔ D) g) :
    ContinuousFilling T (C ⊔ D) (fun x => coordinateMap g x.val) := by
  classical
  let K := T.complex
  let L : Finset (Finset (Option T.Vertex)) := Finset.univ.filter fun s => s ∈ (cone K).faces
  let I := L.filter fun s => none ∉ s ∨ s = {none}
  let color := colorsC C g
  let Q := coneCarrier K C D color
  have hL (s : Finset (Option T.Vertex)) : s ∈ L ↔ s ∈ (cone K).faces := by simp [L]
  have hI' (s : Finset (Option T.Vertex)) : s ∈ I ↔ s ∈ L ∧ (none ∉ s ∨ s = {none}) :=
    Finset.mem_filter
  have hLf : IsFaceFamily L := by
    intro s hs t ht htne
    exact (hL t).mpr (((cone K).isRelLowerSet_faces ((hL s).mp hs)).2 ht htne)
  have hIf : IsFaceFamily I := by
    intro s hs t ht htne
    obtain ⟨hsL, hn | he⟩ := (hI' s).mp hs
    · exact (hI' t).mpr ⟨hLf s hsL t ht htne, Or.inl (fun h => hn (ht h))⟩
    · exact (hI' t).mpr ⟨hLf s hsL t ht htne, Or.inr (by
        obtain ⟨w, hw⟩ := htne
        have hw' : w = none := Finset.mem_singleton.mp (he ▸ ht hw)
        rw [← hw'] at he ⊢
        exact Finset.Subset.antisymm (he ▸ ht) (Finset.singleton_subset_iff.mpr hw))⟩
  have hIL : I ⊆ L := Finset.filter_subset _ _
  have hmissing s (hs : s ∈ L) (hsI : s ∉ I) :
      1 < s.card ∧ IsKConnected (Q s) ((s.card : ℤ) - 2) := by
    have hn : none ∈ s := by by_contra h; exact hsI ((hI' s).mpr ⟨hs, Or.inl h⟩)
    have hs' : 1 < s.card := by
      by_contra! h
      have he : {none} = s :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hn) (by simpa using h)
      exact hsI ((hI' s).mpr ⟨hs, Or.inr he.symm⟩)
    exact ⟨hs', coneCarrier_conn hsize g hg hC hD hI ((hL s).mp hs) hs' hn⟩
  let c : V → ℝ := fun w => if w = v then 1 else 0
  let F : (Option T.Vertex → ℝ) → V → ℝ := fun x =>
    if x none = 0 then coordinateMap g (fun w => x (some w)) else c
  have hbase : Continuous (fun x : Option T.Vertex → ℝ => coordinateMap g (fun w => x (some w))) :=
    (coordinateMap_continuous g).comp (continuous_pi fun w => continuous_apply (some w))
  let Z : Set (Option T.Vertex → ℝ) := {x | x none = 0}
  have hZ : IsClosed Z := isClosed_eq (continuous_apply none) continuous_const
  have hIc : familyPoints I ⊆ Z ∪ facePoints {none} := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_familyPoints.mp hx
    rcases ((hI' s).mp hs).2 with hn | he
    · exact Or.inl (hxs.2 _ hn)
    · exact Or.inr (he ▸ hxs)
  have hFc : ContinuousOn F (familyPoints I) := by
    apply ContinuousOn.mono _ hIc
    apply ContinuousOn.union_of_isClosed _ _ hZ (facePoints_closed _)
    · exact hbase.continuousOn.congr (fun _ hx => if_pos hx)
    · exact continuous_const.continuousOn.congr (fun x hx => if_neg (by
        rw [facePoints_apex hx]; norm_num))
  have hconst : Carries (C ⊓ D) c := by
    exact ⟨{v}, hv, fun w => by by_cases h : w = v <;> simp [c, h]⟩
  have hFC s (hs : s ∈ I) x (hx : x ∈ facePoints s) : Carries (Q s) (F x) := by
    rcases ((hI' s).mp hs).2 with hn | he
    · have hn' := coneBaseFace_nonempty ((hL s).mp (hIL hs)).1 hn
      let hy := realizeBaseFace ((hL s).mp (hIL hs)) hn hx
      have hbase' : (fun w : T.Vertex => x (some w)) ∈ facePoints (coneBaseFace s) :=
        ⟨hy.property.1, fun w hw => hx.2 _ (fun h => hw (mem_coneBaseFace.mpr h))⟩
      have hcarry := carries_coordinateMap hg hy
      have hsub {P : PreAbstractSimplicialComplex V} {t : Finset T.Vertex}
          (hst : coneBaseFace s ⊆ t) (ht : t.image g ∈ P.faces) :
          Carries P (coordinateMap g (fun w => x (some w))) :=
        carries_coordinateMap_of_face (facePoints_mono hst hbase') ht
      rw [show F x = coordinateMap g (fun w => x (some w)) from if_pos (hx.2 _ hn)]
      change Carries (coneCarrier K C D color s) _
      unfold coneCarrier
      apply carries_inf.mpr
      constructor
      · by_cases h : FaceRequires K color s
        · rw [if_pos h]
          rcases h with he | ⟨t, _, hst, ht⟩
          · exact (hn'.ne_empty he).elim
          · exact hsub hst ht
        · rw [if_neg h]
          exact hcarry
      · by_cases h : FaceRequires K (fun t => ¬ color t) s
        · rw [if_pos h]
          rcases h with he | ⟨t, ht, hst, htC⟩
          · exact (hn'.ne_empty he).elim
          · have hCD : t.image g ∈ C.faces ∨ t.image g ∈ D.faces := hg _ ht.1
            exact hsub hst (hCD.resolve_left htC)
        · rw [if_neg h]
          exact hcarry
    · subst s
      have he : coneBaseFace ({none} : Finset (Option T.Vertex)) = ∅ := by ext w; simp
      have hcs : Q {none} = C ⊓ D := by simp [Q, coneCarrier, FaceRequires, he]
      rw [hcs, show F x = c from if_neg (by rw [facePoints_apex hx]; norm_num)]
      exact hconst
  have hF₀ x (hx : x ∈ familyPoints I) w : 0 ≤ F x w := by
    obtain ⟨s, _, hxs⟩ := mem_familyPoints.mp hx
    change 0 ≤ (if x none = 0 then coordinateMap g (fun w => x (some w)) else c) w
    split
    · exact Finset.sum_nonneg fun j _ => hxs.1.1 _
    · unfold c
      split <;> norm_num
  have hFfin : ∃ A : Finset V, ∀ x ∈ familyPoints I, ∀ w ∉ A, F x w = 0 := by
    use insert v (Finset.univ.image g)
    intro x _ w hw
    change (if x none = 0 then coordinateMap g (fun w => x (some w)) else c) w = 0
    rw [Finset.mem_insert, not_or] at hw
    split
    · exact coordinateMap_off_image _ (fun ⟨j, hj⟩ => hw.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
    · simp [c, hw.1]
  obtain ⟨G, hG, hGC, hG₀, ⟨B, hB⟩, hGb⟩ :=
    extend_faceFamily I L hIf hLf hIL Q
      (fun _ _ _ _ h => coneCarrier_antitone K C D color h) hmissing F hFc hFC hF₀ hFfin
  have hn (y : Realization (cone K)) : y.val ∈ familyPoints L := by
    obtain ⟨s, hs, hys⟩ := y.property.2
    exact mem_familyPoints.mpr ⟨s, (hL s).mpr hs, y.property.1, fun w hw => by
      by_contra hn; exact hw (hys w hn)⟩
  let E := fun a : UnitBall n => G ((coneHomeo T).symm a).val
  refine ⟨E, hG.comp_continuous (continuous_subtype_val.comp (coneHomeo T).symm.continuous)
    (fun a => hn ((coneHomeo T).symm a)), ?_, fun a => hG₀ _ (hn _),
    ⟨B, fun a => hB _ (hn _)⟩, ?_⟩
  · intro a
    obtain ⟨s, hs, hxs⟩ := mem_familyPoints.mp (hn ((coneHomeo T).symm a))
    exact carries_mono (coneCarrier_le_sup K C D color s) (hGC s hs _ hxs)
  · intro x
    have hs := support_mem_faces K x
    let s := (coordSupport x.val).map (coneEmb T.Vertex)
    have hsI : s ∈ I := (hI' s).mpr ⟨(hL s).mpr (cone_face hs), Or.inl (by simp [s])⟩
    let y := conePoint (1 : unitInterval) x
    have hys : y.val ∈ facePoints s := by
      refine ⟨y.property.1, ?_⟩
      intro w hw
      cases w with
      | none =>
        change (1 : ℝ) - (1 : unitInterval).val = 0
        simp
      | some j =>
        have hj : x.val j = 0 := by
          by_contra h
          exact hw (Finset.mem_map.mpr ⟨j, mem_coordSupport.mpr h, rfl⟩)
        change (1 : unitInterval).val * x.val j = 0
        simp [hj]
    change G ((coneHomeo T).symm ((coneHomeo T) y)).val = coordinateMap g x.val
    rw [Homeomorph.symm_apply_apply, hGb (mem_familyPoints.mpr ⟨s, hsI, hys⟩)]
    have hy₀ : y.val none = 0 := by change (1 : ℝ) - (1 : unitInterval).val = 0; simp
    rw [show F y.val = coordinateMap g (fun w => y.val (some w)) from if_pos hy₀]
    congr 1
    funext w
    change (1 : unitInterval).val * x.val w = x.val w
    simp

end OMA.MO498181

set_option maxHeartbeats 1000000 in
open OMA.S_mo_498181 OMA.MO498181 in
theorem OMA.solution : type_of% @OMA.S_mo_498181.main := by
  intro V C D
  apply withTop_le_of_int_le
  intro k hk
  have hC := (int_le_conn_iff C k).mp (le_min_iff.mp hk).1
  have hD := (int_le_conn_iff D k).mp (le_min_iff.mp (le_min_iff.mp hk).2).1
  have hI := (int_le_conn_iff (C ⊓ D) (k - 1)).mp
    (le_conn_of_le_add_one (C ⊓ D) (le_min_iff.mp (le_min_iff.mp hk).2).2)
  apply (int_le_conn_iff (C ⊔ D) k).mpr
  intro i hi hik T f hf
  by_cases hfC : IsSimplicialMap T.complex C f
  · exact ballExtension_mono le_sup_left (hC i hi hik T f hfC)
  by_cases hfD : IsSimplicialMap T.complex D f
  · exact ballExtension_mono le_sup_right (hD i hi hik T f hfD)
  by_cases hneg : i = -1
  · subst i
    letI : IsEmpty T.Vertex := zeroSphere_empty T
    exfalso
    apply hfC
    intro s hs
    obtain ⟨v, _⟩ := (T.complex.isRelLowerSet_faces hs).1
    exact isEmptyElim v
  · have hnonempty : ∃ v : V, {v} ∈ (C ⊓ D).faces := by
      apply vertex_of_negOneConnected
      intro j hj hj'
      exact hI j hj (by omega)
    classical
    let n := (i + 1).toNat
    have hn : 0 < n := by dsimp [n]; omega
    have hni : (n : ℤ) = i + 1 := by dsimp [n]; omega
    let U := simplexSphere hn
    let e := U.homeo.trans T.homeo.symm
    let F : Realization U.complex → V → ℝ := fun x => coordinateMap f (e x).val
    have hF : Continuous F :=
      (coordinateMap_continuous f).comp (continuous_subtype_val.comp e.continuous)
    have hFcarry x : Carries (C ⊔ D) (F x) := carries_coordinateMap hf (e x)
    have hF₀ x v : 0 ≤ F x v := Finset.sum_nonneg (fun w _ => (e x).property.1.1 w)
    have hFfin : ∃ A : Finset V, ∀ x v, v ∉ A → F x v = 0 := by
      refine ⟨Finset.univ.image f, fun x v hv => coordinateMap_off_image _ ?_⟩
      rintro ⟨w, h⟩
      exact hv (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h⟩)
    obtain ⟨v, hv⟩ := hnonempty
    obtain ⟨G, hG, hGC, hG₀, hGfin, hGb⟩ :=
      continuousFilling_of_fine_simplicial U hn (simplexSphere_faceSize hn)
        F hF hFcarry hF₀ hFfin (by
          intro d R g hg
          exact filling_of_bounded_simplicial (R.triangulation U) R.faceSize
            (fun j hj hj' => hC j hj (by omega))
            (fun j hj hj' => hD j hj (by omega))
            (fun j hj hj' => hI j hj (by omega)) hv g hg)
    apply hasBallExtension_of_continuousBallExtension T
    refine ⟨G, hG, hGC, hG₀, hGfin, ?_⟩
    intro x
    let y := e.symm x
    have he : U.homeo y = T.homeo x := by
      change U.homeo (U.homeo.symm (T.homeo x)) = T.homeo x
      exact U.homeo.apply_symm_apply _
    have hb : radialBall U 1 y =
        ⟨(T.homeo x).val, Metric.sphere_subset_closedBall (T.homeo x).property⟩ := by
      apply Subtype.ext
      rw [radialBall_val, he]
      exact one_smul ℝ _
    rw [← hb, hGb]
    change coordinateMap f (e (e.symm x)).val = coordinateMap f x.val
    rw [e.apply_symm_apply]
