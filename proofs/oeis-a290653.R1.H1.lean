import OMAReductions.R_oeis_a290653_R1

/-!
The common-frame proof below is reused from @csjune's merged
`proofs/oeis-a290653.R2.H1.lean`, together with the distance, scaling and
diameter lemmas from `reductions/oeis-a290653.R2.lean`. The area, lower-bound
and barycentric feasibility arguments follow that construction.
-/
open Set MeasureTheory OMA.S_oeis_a290653

namespace FrameGeometry
theorem scaled_distance (k : ℝ) (v x y : Plane) :
    dist (k • x + v) (k • y + v) = |k| * dist x y := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

theorem scaled_triangle {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S)
    {k : ℝ} (hk : k ≠ 0) (v : Plane) :
    IsEquilateralTriangle (|k| * L) ((fun x => k • x + v) '' S) := by
  obtain ⟨hs,p,q,r,pq,qr,rp,rfl⟩ := outer
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  refine ⟨mul_pos (abs_pos.mpr hk) hs, k • p+v,k • q+v,k • r+v,
    by rw [scaled_distance,pq],by rw [scaled_distance,qr],by rw [scaled_distance,rp],?_⟩
  have image := F.image_convexHull {p,q,r}
  simp only [Set.image_insert_eq,Set.image_singleton] at image
  exact image

theorem triangle_diameter {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S) :
    Metric.diam S = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,rfl⟩ := outer
  rw [convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le pos.le ?_) ?_
  · intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl|rfl|rfl) <;> rcases hy with (rfl|rfl|rfl) <;> grind [dist_comm,dist_self]
  · rw [← pq]
    exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (by simp) (by simp)

end FrameGeometry

open Set MeasureTheory OMA.S_oeis_a290653

namespace TriangleContacts

private lemma proper_line (x y : Plane) : line[ℝ,x,y] ≠ ⊤ := by
  intro h
  have dim := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h] at dim
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at dim
  omega

/-- Any two points of an open convex planar set avoiding a given finite set
can be joined inside the set by a broken line avoiding those points. -/
theorem joined_away {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) {x y : Plane} (hx : x ∈ U \ (V : Set Plane))
    (hy : y ∈ U \ (V : Set Plane)) : JoinedIn (U \ (V : Set Plane)) x y := by
  classical
  let blocked (t : Plane) : Set Plane := ⋃ v : (V : Set Plane), (line[ℝ,t,v.val] : Set Plane)
  have null (t : Plane) : volume (blocked t) = 0 := measure_iUnion_null fun v =>
    Measure.addHaar_affineSubspace volume _ (proper_line t v.val)
  have pos := ho.measure_pos volume (Set.nonempty_of_mem hx.1)
  have outside : ¬ U ⊆ blocked x ∪ blocked y := fun h => pos.ne'
    (measure_mono_null h (measure_union_null (null x) (null y)))
  obtain ⟨z, hz, havoid⟩ := Set.not_subset.mp outside
  have path (t : Plane) (ht : t ∈ U \ (V : Set Plane)) (good : z ∉ blocked t) :
      JoinedIn (U \ (V : Set Plane)) t z := by
    apply JoinedIn.of_segment_subset
    intro v hv
    refine ⟨hc.segment_subset ht.1 hz hv, ?_⟩
    intro hvV
    have col := (mem_segment_iff_wbtw.mp hv).collinear
    have ne : t ≠ v := fun eq => ht.2 (eq ▸ hvV)
    have hit : z ∈ line[ℝ,t,v] :=
      col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne
    exact good (Set.mem_iUnion.mpr ⟨⟨v,hvV⟩,hit⟩)
  exact (path x hx fun h => havoid (Or.inl h)).trans (path y hy fun h => havoid (Or.inr h)).symm

/-- A property passed across every nonvertex contact propagates to all members
of a finite closed cover, provided each one meets the punctured region. -/
theorem propagate {ι : Type*} [Finite ι] {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) (T : ι → Set Plane) (closed : ∀ i, IsClosed (T i))
    (cover : U ⊆ ⋃ i, T i) (meets : ∀ i, ((U \ (V : Set Plane)) ∩ T i).Nonempty)
    (P : ι → Prop) (step : ∀ i j, ∀ z ∈ U \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : ι} (hi : P i) : P j := by
  classical
  by_contra hj
  let D := U \ (V : Set Plane)
  obtain ⟨x, hx, hxi⟩ := meets i
  obtain ⟨y, hy, hyj⟩ := meets j
  have connected : IsPathConnected D := ⟨x,hx,fun t ht => joined_away ho hc V hx ht⟩
  let yes := ⋃ k : {k // P k}, T k.val
  let no := ⋃ k : {k // ¬ P k}, T k.val
  have left : IsClosed yes := isClosed_iUnion_of_finite fun k => closed k.val
  have right : IsClosed no := isClosed_iUnion_of_finite fun k => closed k.val
  have covered : D ⊆ yes ∪ no := by
    intro z hz
    obtain ⟨k, ht⟩ := Set.mem_iUnion.mp (cover hz.1)
    by_cases hk : P k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
  obtain ⟨z, hz, za, zb⟩ := isPreconnected_closed_iff.mp connected.isConnected.isPreconnected
    yes no left right covered ⟨x,hx,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩⟩
      ⟨y,hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp za
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp zb
  exact b.prop (step a.val b.val z hz ha hb a.prop)

/-- Positive side length forces full affine dimension, including for real vertices. -/
theorem triangle_facts {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) :
    IsClosed T ∧ Convex ℝ T ∧ (interior T).Nonempty := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := h
  refine ⟨(Set.toFinite _).isClosed_convexHull ℝ,convex_convexHull _ _,?_⟩
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans hrp
    have hqp := (dist_comm q p).trans hpq
    have hrq := (dist_comm r q).trans hqr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  have span := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at span
  exact span

/-- For an actual dissection the graph joining tiles at nonvertex contacts in
the outer interior is connected.  The finite exceptional set may be chosen freely. -/
theorem dissection_propagate {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (V : Finset Plane) (P : Fin n → Prop)
    (step : ∀ i j, ∀ z ∈ interior S \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : Fin n} (hi : P i) : P j := by
  classical
  have incl (k : Fin n) : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  apply propagate isOpen_interior (triangle_facts outer).2.1.interior V T
    (fun k => (triangle_facts (tiles k)).1) (union_eq.symm ▸ interior_subset) _ P step hi
  intro k
  have pos := isOpen_interior.measure_pos volume (triangle_facts (tiles k)).2.2
  have outside : ¬ interior (T k) ⊆ (V : Set Plane) := fun h => pos.ne'
    (measure_mono_null h (V.finite_toSet.measure_zero _))
  obtain ⟨z,hz,hv⟩ := Set.not_subset.mp outside
  exact ⟨z,⟨interior_mono (incl k) hz,hv⟩,interior_subset hz⟩

/-- A nonvertex maximizer in a polytope forces two distinct vertices on its
supporting hyperplane.  No generic-position assumption is needed. -/
theorem exposed_vertices {A : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ A)
    (nonvertex : z ∉ A) (f : StrongDual ℝ Plane) (bound : ∀ x ∈ A, f x ≤ f z) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f z ∧ f y = f z := by
  classical
  have reaches : ∃ u ∈ A, f u = f z := by
    by_contra! none
    have low : Convex ℝ {x : Plane | f x < f z} := (convex_Iio _).linear_preimage f.toLinearMap
    have hzlow := convexHull_min (fun x hx => (bound x hx).lt_of_ne (none x hx)) low hz
    exact (lt_irrefl (f z)) hzlow
  obtain ⟨u,hu,hfu⟩ := reaches
  by_contra! one
  let K : Set Plane := {x | f x < f z ∨ x = u}
  have convexK : Convex ℝ K := by
    apply convex_iff_openSegment_subset.mpr
    rintro x (hx|rfl) y (hy|rfl) _ ⟨a,b,ha,hb,hab,rfl⟩
    · left
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx),
        mul_pos hb (sub_pos.mpr hy)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos hb (sub_pos.mpr hy)]
    · right
      rw [← add_smul,hab,one_smul]
  have sub : A ⊆ K := by
    intro x hx
    rcases (bound x hx).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr (by
        by_contra h
        exact one u hu x hx (Ne.symm h) hfu eq)
  rcases convexHull_min sub convexK hz with lt|eq
  · exact (lt_irrefl _) lt
  · exact nonvertex (eq ▸ hu)

/-- Nonzero functionals constant on a line between distinct vertices.
For a triangle these encode precisely its three unoriented edge directions. -/
def edgeNormals (V : Set Plane) : Set (StrongDual ℝ Plane) :=
  {f | f ≠ 0 ∧ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ f x = f y}

/-- Distinct tiles meeting away from both vertex sets have parallel edges. -/
theorem contact_normal {A B VA VB : Set Plane} {z : Plane}
    (ha : A = convexHull ℝ VA) (hb : B = convexHull ℝ VB)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (dis : Disjoint (interior A) (interior B)) (za : z ∈ A) (zb : z ∈ B)
    (nva : z ∉ VA) (nvb : z ∉ VB) : (edgeNormals VA ∩ edgeNormals VB).Nonempty := by
  have ca : Convex ℝ A := ha ▸ convex_convexHull ℝ VA
  have cb : Convex ℝ B := hb ▸ convex_convexHull ℝ VB
  have sub : interior B ⊆ (interior A)ᶜ := fun x h hx => Set.disjoint_left.mp dis hx h
  have cls : closure (interior B) ⊆ (interior A)ᶜ := closure_minimal sub isOpen_interior.isClosed_compl
  rw [cb.closure_interior_eq_closure_of_nonempty_interior ib] at cls
  have sep : Disjoint (interior A) B :=
    Set.disjoint_left.mpr fun _ hx hy => cls (subset_closure hy) hx
  obtain ⟨f,c,hn,lo,up⟩ := geometric_hahn_banach_of_nonempty_interior ca cb sep ia ⟨z,zb⟩
  have eq := le_antisymm (lo z za) (up z zb)
  obtain ⟨p,hp,q,hq,hpq,ep,eq'⟩ := exposed_vertices (ha ▸ za) nva f (by
    intro x hx
    rw [eq]
    exact lo x (ha ▸ subset_convexHull ℝ VA hx))
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := exposed_vertices (hb ▸ zb) nvb (-f) (by
    intro x hx
    change -f x ≤ -f z
    rw [eq]
    exact neg_le_neg (up x (hb ▸ subset_convexHull ℝ VB hx)))
  refine ⟨f,⟨hn,p,hp,q,hq,hpq,ep.trans eq'.symm⟩,hn,u,hu,v,hv,huv,?_⟩
  exact neg_injective (eu.trans ev.symm)

/-- In every geometric dissection, any two tiles can be joined by a chain
of tiles with shared unoriented edge directions. -/
theorem edge_chain {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (V : Fin n → Finset Plane) (hull : ∀ i, T i = convexHull ℝ (V i : Set Plane))
    (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (edgeNormals (V a) ∩ edgeNormals (V b)).Nonempty) i j := by
  classical
  let allV := Finset.univ.biUnion V
  have avoids {z : Plane} (hz : z ∉ (allV : Set Plane)) (k : Fin n) : z ∉ (V k : Set Plane) :=
    fun h => hz (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)
  apply dissection_propagate outer tiles union_eq allV _ _ (Relation.ReflTransGen.refl (a := i))
  intro a b z hz za zb path
  by_cases eq : a = b
  · exact eq ▸ path
  · exact path.tail (contact_normal (hull a) (hull b) (triangle_facts (tiles a)).2.2
      (triangle_facts (tiles b)).2.2 (dis a b eq) za zb (avoids hz.2 a) (avoids hz.2 b))

/-- Two finite vertex configurations are related by a translation and a
nonzero signed scalar dilation. -/
def Homothetic (A B : Set Plane) : Prop :=
  ∃ (k : ℝ) (_ : k ≠ 0) (v : Plane), B = (fun x => k • x + v) '' A

theorem Homothetic.refl (A : Set Plane) : Homothetic A A :=
  ⟨1,one_ne_zero,0,by simp⟩

theorem Homothetic.trans {A B C : Set Plane} (h : Homothetic A B) (g : Homothetic B C) :
    Homothetic A C := by
  obtain ⟨k,hk,v,rfl⟩ := h
  obtain ⟨l,hl,w,rfl⟩ := g
  refine ⟨l*k,mul_ne_zero hl hk,l • v+w,?_⟩
  simp [Set.image_image, smul_add, smul_smul, add_assoc]

private theorem along_kernel (f : StrongDual ℝ Plane) (hn : f ≠ 0) {a b d e : Plane}
    (hab : a ≠ b) (hde : d ≠ e) (ha : f a = f b) (hd : f d = f e) :
    ∃ k : ℝ, k ≠ 0 ∧ k • (b-a) = e-d := by
  have hn' : f.toLinearMap ≠ 0 := fun h => hn (by ext x; exact LinearMap.congr_fun h x)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hn'
  rw [finrank_euclideanSpace_fin] at dim
  let v : f.toLinearMap.ker := ⟨b-a,by change f (b-a) = 0; rw [map_sub,ha,sub_self]⟩
  let w : f.toLinearMap.ker := ⟨e-d,by change f (e-d) = 0; rw [map_sub,hd,sub_self]⟩
  have nz : v ≠ 0 := fun eq => hab ((sub_eq_zero.mp (congrArg Subtype.val eq)).symm)
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) v nz).mp (by omega) w
  have raw : k • (b-a) = e-d := congrArg Subtype.val hk
  exact ⟨k,fun zero => hde (sub_eq_zero.mp (by simpa [zero] using raw.symm)).symm,raw⟩

/-- A parallel pair of sides fixes the whole unoriented equilateral frame.
Once the first two vertices match, the third lies at one of two circle
intersections, interchanged by central reflection about the side midpoint. -/
theorem parallel_triangles {a b c d e t : Plane} (hab : a ≠ b) (hde : d ≠ e)
    (ca : dist c a = dist a b) (cb : dist c b = dist a b)
    (td : dist t d = dist d e) (te : dist t e = dist d e)
    (f : StrongDual ℝ Plane) (hf : f ≠ 0) (fab : f a = f b) (fde : f d = f e) :
    Homothetic {a,b,c} {d,e,t} := by
  obtain ⟨k,hk,parallel⟩ := along_kernel f hf hab hde fab fde
  let v := d - k • a
  let w := k • c + v
  have fa : k • a + v = d := by dsimp [v]; abel
  have fb : k • b + v = e := by rw [smul_sub] at parallel; dsimp [v]; rw [← sub_add_cancel e d,← parallel]; abel
  have len : dist d e = |k| * dist a b := by simpa only [fa,fb] using FrameGeometry.scaled_distance k v a b
  have wd : dist w d = dist d e := by simpa only [w,fa,ca,← len] using FrameGeometry.scaled_distance k v c a
  have we : dist w e = dist d e := by simpa only [w,fb,cb,← len] using FrameGeometry.scaled_distance k v c b
  let w' := d+e-w
  have wd' : dist w' d = dist d e := by
    rw [← we, dist_comm w e, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have we' : dist w' e = dist d e := by
    rw [← wd, dist_comm w d, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have different : w ≠ w' := by
    intro eq
    have sum : d+e = w+w := sub_eq_iff_eq_add.mp eq.symm
    have mid : midpoint ℝ d e = w := by
      rw [midpoint_eq_smul_add, sum, ← two_smul ℝ w, smul_smul]
      norm_num
    have len' := dist_midpoint_left (𝕜 := ℝ) d e
    rw [mid,wd,Real.norm_two] at len'
    linarith [dist_pos.mpr hde]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hde different wd wd' td we we' te with h|h
  · refine ⟨k,hk,v,?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,fa,fb,h,w]
  · let v' := d+e-v
    have ga : -k • a+v' = e := by rw [neg_smul]; dsimp [v']; rw [← fa]; abel
    have gb : -k • b+v' = d := by rw [neg_smul]; dsimp [v']; rw [← fb]; abel
    have gc : -k • c+v' = w' := by rw [neg_smul]; dsimp [v',w',w]; abel
    refine ⟨-k,neg_ne_zero.mpr hk,v',?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,ga,gb,gc,h]
    exact Set.insert_comm _ _ _

def Regular (V : Set Plane) : Prop :=
  ∃ (s : ℝ) (p q r : Plane), 0 < s ∧ V = {p,q,r} ∧
    dist p q = s ∧ dist q r = s ∧ dist r p = s

private theorem edge_vertices {V : Set Plane} (regular : Regular V) {f : StrongDual ℝ Plane}
    (edge : f ∈ edgeNormals V) : ∃ a b c : Plane, V = {a,b,c} ∧ a ≠ b ∧ f a = f b ∧
    dist c a = dist a b ∧ dist c b = dist a b := by
  obtain ⟨s,p,q,r,hs,rfl,pq,qr,rp⟩ := regular
  obtain ⟨_,a,ha,b,hb,hab,ef⟩ := edge
  have qp := (dist_comm q p).trans pq
  have rq := (dist_comm r q).trans qr
  have pr := (dist_comm p r).trans rp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;> try contradiction
  all_goals first
    | exact ⟨_,_,p,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,q,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,r,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto),
        hab,ef,(by grind),(by grind)⟩

theorem edge_rigidity {A B : Set Plane} (ra : Regular A) (rb : Regular B)
    (h : (edgeNormals A ∩ edgeNormals B).Nonempty) : Homothetic A B := by
  obtain ⟨f,ha,hb⟩ := h
  obtain ⟨a,b,c,va,ab,fa,ca,cb⟩ := edge_vertices ra ha
  obtain ⟨d,e,t,vb,de,fd,td,te⟩ := edge_vertices rb hb
  rw [va,vb]
  exact parallel_triangles ab de ca cb td te f ha.1 fa fd

theorem Homothetic.hull {A B : Set Plane} (h : Homothetic A B) :
    Homothetic (convexHull ℝ A) (convexHull ℝ B) := by
  obtain ⟨k,hk,v,rfl⟩ := h
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  exact ⟨k,hk,v,(F.image_convexHull A).symm⟩

private theorem regular_vertices {s : ℝ} {T : Set Plane} (tile : IsEquilateralTriangle s T) :
    ∃ V : Finset Plane, Regular (V : Set Plane) ∧ T = convexHull ℝ (V : Set Plane) := by
  classical
  obtain ⟨hs,p,q,r,pq,qr,rp,h⟩ := tile
  refine ⟨{p,q,r},⟨s,p,q,r,hs,by simp,pq,qr,rp⟩,?_⟩
  simpa using h

/-- All tiles of a dissection are translates of signed dilates of any chosen
tile, even with arbitrary real vertices and non-edge-to-edge contacts. -/
theorem tile_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i j : Fin n) :
    Homothetic (T i) (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  have chain := edge_chain outer tiles union_eq dis V hull i j
  have same : Homothetic (V i) (V j) := by
    induction chain with
    | refl => exact .refl _
    | tail _ next ih => exact ih.trans (edge_rigidity (reg _) (reg _) next)
  rw [hull i,hull j]
  exact same.hull

private theorem side_support {a b : Plane} (ab : a ≠ b) (c : Plane) :
    ∃ f : StrongDual ℝ Plane, f ≠ 0 ∧ f a = f b ∧ f c ≤ f a := by
  let line := Submodule.span ℝ ({b-a} : Set Plane)
  have rank : Module.finrank ℝ line = 1 := finrank_span_singleton (sub_ne_zero.mpr ab.symm)
  have proper : line < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at rank
    contradiction)
  obtain ⟨g,hg,sub⟩ := line.exists_le_ker_of_lt_top proper
  let f : StrongDual ℝ Plane := ⟨g,g.continuous_of_finiteDimensional⟩
  have nz : f ≠ 0 := fun h => hg (by ext x; exact DFunLike.congr_fun h x)
  have z : g (b-a) = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
  have ef : f a = f b := (sub_eq_zero.mp ((g.map_sub b a).symm.trans z)).symm
  rcases le_total (f c) (f a) with le|le
  · exact ⟨f,nz,ef,le⟩
  · exact ⟨-f,neg_ne_zero.mpr nz,congrArg Neg.neg ef,neg_le_neg le⟩

/-- The frame of the outer triangle coincides with the frame of every tile.
The outer side has infinitely many points, so one of its points avoids every
tile vertex and exposes an actual tile edge on that side. -/
theorem outer_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (j : Fin n) :
    Homothetic S (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  obtain ⟨pos,a,b,c,ab,bc,ca,hs⟩ := outer
  have ne : a ≠ b := dist_pos.mp (ab.symm ▸ pos)
  obtain ⟨f,fn,fe,fc⟩ := side_support ne c
  have bound : S ⊆ {x | f x ≤ f a} := by
    rw [hs]
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage f.toLinearMap)
    intro x hx
    change f x ≤ f a
    rcases hx with rfl|rfl|eq
    · exact le_rfl
    · exact fe.ge
    · exact eq ▸ fc
  have inf : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ ne).injOn (Set.Icc_infinite zero_lt_one)
  obtain ⟨z,hz,avoid⟩ := inf.exists_notMem_finset (Finset.univ.biUnion V)
  have zs : z ∈ S := by
    rw [hs]
    apply (convex_convexHull ℝ _).segment_subset _ _ hz <;> apply subset_convexHull <;> simp
  have fz : f z = f a := by
    obtain ⟨u,v,_,_,h,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul,← fe,← add_mul,h,one_mul]
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (union_eq.symm ▸ zs)
  have incl : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  obtain ⟨x,hx,y,hy,xy,ex,ey⟩ := exposed_vertices (hull k ▸ hk)
    (fun h => avoid (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)) f (by
      intro p hp
      rw [fz]
      exact bound (incl (hull k ▸ subset_convexHull ℝ (V k : Set Plane) hp)))
  have hframe := edge_rigidity (A := {a,b,c}) (B := (V k : Set Plane))
    ⟨L,a,b,c,pos,rfl,ab,bc,ca⟩ (reg k)
    ⟨f,⟨fn,a,by simp,b,by simp,ne,fe⟩,fn,x,hx,y,hy,xy,ex.trans ey.symm⟩
  have seed : Homothetic S (T k) := by rw [hs,hull k]; exact hframe.hull
  exact seed.trans (tile_homothety ⟨pos,a,b,c,ab,bc,ca,hs⟩ tiles union_eq dis k j)

end TriangleContacts

private theorem common_frame : ∀ (n : ℕ) (L : ℝ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
  IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) →
  (⋃ i, T i) = S → (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
  ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = s i ∧ T i = (fun x => ((d : ℝ) / L) • x + v) '' S := by
  intro n L S s T outer tiles cover dis i
  obtain ⟨k,hk,v,place⟩ := TriangleContacts.outer_homothety outer tiles cover dis i
  have scaled := FrameGeometry.scaled_triangle outer hk v
  rw [← place] at scaled
  have len := (FrameGeometry.triangle_diameter scaled).symm.trans
    (FrameGeometry.triangle_diameter (tiles i))
  rcases le_or_gt 0 k with h|h
  · refine ⟨(s i : ℤ),v,by simp,?_⟩
    have ratio : (s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by simpa [abs_of_nonneg h] using len.symm)
    simpa only [Int.cast_natCast,ratio] using place
  · refine ⟨-(s i : ℤ),v,by simp,?_⟩
    have ratio : -(s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by
      rw [abs_of_neg h,neg_mul] at len
      linarith)
    simpa only [Int.cast_neg,Int.cast_natCast,ratio] using place


open Set MeasureTheory OMA.S_oeis_a290653
open scoped Pointwise ENNReal

namespace DissectionArea

private theorem compact_triangle {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) : IsCompact T := by
  obtain ⟨_,p,q,r,_,_,_,rfl⟩ := h
  exact (Set.toFinite _).isCompact_convexHull ℝ

/-- Finite coverings of triangles are additive in area when the interiors are pairwise disjoint. -/
theorem area_additive {n : ℕ} {S : Set Plane} {s : Fin n → ℝ} {T : Fin n → Set Plane}
    (tiles : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i, T i) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) :
    volume.real S = ∑ i, volume.real (T i) := by
  have interior_eq (i : Fin n) : interior (T i) =ᵐ[volume] T i :=
    interior_ae_eq_of_null_frontier ((TriangleContacts.triangle_facts (tiles i)).2.1.addHaar_frontier volume)
  have unions : (⋃ i, interior (T i)) =ᵐ[volume] ⋃ i, T i := by
    filter_upwards [ae_all_iff.mpr interior_eq] with x hx
    change (x ∈ ⋃ i, interior (T i)) = (x ∈ ⋃ i, T i)
    simp only [mem_iUnion]
    exact propext (exists_congr (fun i => Iff.of_eq (hx i)))
  have areas := measureReal_biUnion_finset (μ := volume) (s := Finset.univ)
    (f := fun i => interior (T i)) (fun i _ j _ ne => dis i j ne)
    (fun _ _ => isOpen_interior.measurableSet)
    (fun i _ => ne_of_lt (lt_of_le_of_lt (measure_mono interior_subset) (compact_triangle (tiles i)).measure_lt_top))
  rw [← cover, ← measureReal_congr unions]
  simpa [fun i => measureReal_congr (interior_eq i)] using areas

/-- The signed tile lengths of every common-frame dissection satisfy the squared-area identity. -/
theorem sum_squared_sides {n : ℕ} {L : ℝ} {S : Set Plane} {d : Fin n → ℤ} {v : Fin n → Plane}
    (outer : IsEquilateralTriangle L S) (nz : ∀ i, d i ≠ 0)
    (cover : (⋃ i, (fun x => ((d i : ℝ) / L) • x + v i) '' S) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior ((fun x => ((d i : ℝ) / L) • x + v i) '' S))
      (interior ((fun x => ((d j : ℝ) / L) • x + v j) '' S))) :
    (∑ i, (d i : ℝ)^2) = L^2 := by
  let T (i : Fin n) := (fun x => ((d i : ℝ) / L) • x + v i) '' S
  have hn (i : Fin n) : (d i : ℝ) / L ≠ 0 := div_ne_zero (by exact_mod_cast nz i) outer.1.ne'
  have tiles (i : Fin n) := FrameGeometry.scaled_triangle outer (hn i) (v i)
  have factor (i : Fin n) : volume.real (T i) = ((d i : ℝ) / L)^2 * volume.real S := by
    have eq : T i = (fun y => y + v i) '' ((((d i : ℝ) / L) • S) : Set Plane) := by
      rw [← image_smul, image_image]
    simp only [Measure.real, eq, image_add_right, measure_preimage_add_right, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, abs_of_nonneg (sq_nonneg ((d i : ℝ)/L)), ENNReal.toReal_ofReal (sq_nonneg ((d i : ℝ)/L))]
  have total : volume.real S = ∑ i, volume.real (T i) := area_additive (T := T) tiles cover dis
  have hpos : 0 < volume.real S := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume (TriangleContacts.triangle_facts outer).2.2) (measure_mono interior_subset)))
    (compact_triangle outer).measure_ne_top
  simp_rw [factor, div_pow] at total
  rw [← Finset.sum_mul, ← Finset.sum_div] at total
  have one : (∑ i, (d i : ℝ)^2) / L^2 = 1 := by nlinarith
  exact (div_eq_one_iff_eq (pow_ne_zero _ outer.1.ne')).mp one

private theorem corner_basis {S : Set Plane} {L : ℝ} (outer : IsEquilateralTriangle L S) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane, S = convexHull ℝ (range b) ∧
      ∀ i j, i ≠ j → dist (b i) (b j) = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,hull⟩ := outer
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans rp
    have hqp := (dist_comm q p).trans pq
    have hrq := (dist_comm r q).trans qr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  let b : AffineBasis (Fin 3) ℝ Plane := ⟨![p,q,r], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  refine ⟨b, ?_, ?_⟩
  · change S = convexHull ℝ (range ![p,q,r])
    simpa only [Matrix.range_cons, Matrix.range_empty, singleton_union, insert_empty_eq] using hull
  · intro i j ne
    change dist (![p,q,r] i) (![p,q,r] j) = L
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm p r, dist_comm q p, dist_comm r q]

private theorem coord_homothety (f : Plane →ᵃ[ℝ] ℝ) (t : ℝ) (v y : Plane) :
    f (t • y + v) = t * f y + (f v - t * f 0) := by
  rw [f.decomp]
  simp [smul_eq_mul]
  ring

end DissectionArea

open DissectionArea

private theorem normalize_dissection : ∀ n : ℕ, HasPerfectDissection n →
  ∃ (t : Fin n → ℝ) (w : Fin n → Fin 3 → ℝ),
    (∀ i, t i ≠ 0) ∧ Function.Injective t ∧ (∑ i, t i ^ 2) = 1 ∧
    (∀ i, (∑ j, w i j) = 1 - t i) ∧
    (∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i) ∧
    (∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 ≤ x j) →
      ∃ i, ∀ j, 0 ≤ t i * (x j - w i j)) ∧
    (∀ i k, i ≠ k → ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 →
      (∀ j, 0 < t i * (x j - w i j)) → ¬ ∀ j, 0 < t k * (x j - w k j)) := by
  classical
  intro n h
  obtain ⟨L,S,s,T,outer,tiles,cover,dis,perfect⟩ := h
  choose d v size place using common_frame n L S s T outer tiles cover dis
  have nz (i : Fin n) : d i ≠ 0 := by
    intro zero
    have pos := (tiles i).1
    simp [← size i,zero] at pos
  let t (i : Fin n) := (d i : ℝ)/L
  have tn (i : Fin n) : t i ≠ 0 := div_ne_zero (by exact_mod_cast nz i) outer.1.ne'
  have inj : Function.Injective t := by
    intro i j eq
    by_contra ne
    apply perfect i j ne (v j - v i)
    change (d i : ℝ)/L = (d j : ℝ)/L at eq
    rw [place j,place i,image_image,eq]
    congr 1; funext z; abel
  have owned : (⋃ i, (fun z => t i • z + v i) '' S) = S := by simpa only [t, ← place] using cover
  have apart : ∀ i j, i ≠ j → Disjoint (interior ((fun z => t i • z + v i) '' S))
      (interior ((fun z => t j • z + v j) '' S)) := by simpa only [t, ← place] using dis
  have area := sum_squared_sides outer nz owned apart
  obtain ⟨b,hull,_⟩ := DissectionArea.corner_basis outer
  let w (i : Fin n) (j : Fin 3) := b.coord j (v i) - t i * b.coord j 0
  have tr (i : Fin n) (j : Fin 3) (y : Plane) : b.coord j (t i • y + v i) = t i * b.coord j y + w i j :=
    DissectionArea.coord_homothety (b.coord j) (t i) (v i) y
  have vertex (j : Fin 3) : b j ∈ S := hull ▸ subset_convexHull ℝ _ (mem_range_self j)
  have in_tile (i : Fin n) (z : Plane) (hz : z ∈ S) : t i • z + v i ∈ S := by
    rw [← cover]
    exact mem_iUnion_of_mem i (place i ▸ mem_image_of_mem _ hz)
  have inside (z : Plane) (hz : z ∈ S) (j : Fin 3) : 0 ≤ b.coord j z := by
    rw [hull,b.convexHull_eq_nonneg_coord] at hz
    exact hz j
  have coord_point (x : Fin 3 → ℝ) (hsum : (∑ j, x j) = 1) (j : Fin 3) :
      b.coord j (Finset.univ.affineCombination ℝ b x) = x j :=
    b.coord_apply_combination_of_mem (Finset.mem_univ j) hsum
  have strict_inside (i : Fin n) (z : Plane) (hs : ∀ j, 0 < t i * (b.coord j z - w i j)) : z ∈ interior (T i) := by
    let y := (t i)⁻¹ • (z - v i)
    have rebuild : t i • y + v i = z := by simp [y, smul_smul, tn]
    have hy : y ∈ interior S := by
      rw [hull,b.interior_convexHull]
      intro j
      have hh := hs j
      rw [← rebuild, tr, add_sub_cancel_right, ← mul_assoc] at hh
      exact pos_of_mul_pos_right hh (mul_self_nonneg _)
    have isopen : IsOpenMap (fun y : Plane => t i • y + v i) :=
      (isOpenMap_add_right (v i)).comp ((isUnit_iff_ne_zero.mpr (tn i)).isOpenMap_smul)
    rw [place i, ← rebuild]
    exact isopen.image_interior_subset _ (mem_image_of_mem _ hy)
  refine ⟨t,w,tn,inj,?_,?_,?_,?_,?_⟩
  · simp only [t,div_pow,← Finset.sum_div,area,div_self (pow_ne_zero 2 outer.1.ne')]
  · intro i
    simp [w,Finset.sum_sub_distrib,← Finset.mul_sum]
  · intro i j
    obtain ⟨l,hl⟩ := exists_ne j
    have low := inside _ (in_tile i _ (vertex l)) j
    have high := inside _ (in_tile i _ (vertex j)) j
    rw [tr,b.coord_apply_ne hl.symm,mul_zero,zero_add] at low
    rw [tr,b.coord_apply_eq,mul_one] at high
    exact ⟨low,by linarith⟩
  · intro x hsum nonneg
    let z := Finset.univ.affineCombination ℝ b x
    have hz : z ∈ S := by rw [hull,b.convexHull_eq_nonneg_coord]; intro j; simpa only [z,coord_point x hsum] using nonneg j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover ▸ hz)
    rw [place i] at hi
    obtain ⟨y,hy,hyz⟩ := hi
    change t i • y + v i = z at hyz
    refine ⟨i,fun j => ?_⟩
    have eq := tr i j y
    rw [hyz,show b.coord j z = x j from coord_point x hsum j] at eq
    rw [eq,add_sub_cancel_right,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (inside _ hy j)
  · intro i k ne x hsum hi hk
    let z := Finset.univ.affineCombination ℝ b x
    exact Set.disjoint_left.mp (dis i k ne) (strict_inside i z (by simpa only [z,coord_point x hsum] using hi))
      (strict_inside k z (by simpa only [z,coord_point x hsum] using hk))


/-!
# Small perfect equilateral dissections

This proof treats the normalized real configuration of the geometric normalization.
Three corner tiles have distinct increasing side lengths. Gaps at the smallest
corner force two further upright tiles. Each of three distinct internal lines
then supports an inverted tile. With precisely eight tiles, coverage at both
ends of an internal side forces an upright length to repeat.

The enumerative result for the full range through size fourteen is due to
Drápal and Hämäläinen, “An enumeration of equilateral triangle dissections,”
https://arxiv.org/abs/0910.5199. The argument here uses only edge incidences.
-/

namespace SmallDissection

private abbrev Vec := Fin 3 → ℝ
private def corner (i : Fin 3) : Vec := fun j => if j = i then 1 else 0
private def closedTile (t : ℝ) (w x : Vec) : Prop := ∀ j, 0 ≤ t * (x j - w j)
private def openTile (t : ℝ) (w x : Vec) : Prop := ∀ j, 0 < t * (x j - w j)
private def offset (i : Fin 3) (t : ℝ) : Vec := fun l => if l = i then 1 - t else 0
private def pt (i j : Fin 3) (a b c : ℝ) : Vec := fun l => if l=i then a else if l=j then b else c

private lemma pt_sum {i j : Fin 3} (hij : i≠j) (a b c : ℝ) : (∑ l, pt i j a b c l) = a+b+c := by
  fin_cases i <;> fin_cases j <;> simp_all [pt,Fin.sum_univ_three] <;> ring

private lemma pt_values {i j k : Fin 3} (h : i≠j) (hki : k≠i) (hkj : k≠j) (a b c : ℝ) :
    pt i j a b c i = a ∧ pt i j a b c j = b ∧ pt i j a b c k = c := by simp [pt,h.symm,hki,hkj]

private lemma all_three {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) : ∀ l, l=i ∨ l=j ∨ l=k := by
  revert i j k; decide

private lemma sum_three {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) (w : Vec) : (∑ l, w l) = w i + w j + w k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

private lemma anchored {i : Fin 3} {t : ℝ} {w : Vec} (tn : t≠0) (ws : (∑ l, w l) = 1-t)
    (wb : ∀ j, 0≤w j ∧ 0≤w j+t) (hc : closedTile t w (corner i)) : 0<t ∧ w = offset i t := by
  have positive : 0<t := by
    by_contra! ht
    have neg : t<0 := lt_of_le_of_ne ht tn
    have at_i := nonpos_of_mul_nonneg_right (hc i) neg
    simp [corner] at at_i
    have b0 := (wb 0).2
    have b1 := (wb 1).2
    have b2 := (wb 2).2
    rw [Fin.sum_univ_three] at ws
    fin_cases i <;> dsimp at at_i <;> linarith
  have off (j : Fin 3) (ne : j≠i) : w j = 0 := by
    have h := nonneg_of_mul_nonneg_right (hc j) positive
    simp [corner,ne] at h
    linarith [(wb j).1]
  have at_i : w i = 1-t := by
    rw [← ws]
    symm
    apply Finset.sum_eq_single i
    · exact fun j _ ne => off j ne
    · simp
  refine ⟨positive, funext (fun j => ?_)⟩
  by_cases h : j=i
  · subst j; simpa [offset] using at_i
  · simpa [offset,h] using off j h

private lemma sides_fit {i j k : Fin 3} {a b : ℝ} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (ha : 0<a) (hb : 0<b) (sa : a<1) (sb : b<1)
    (dis : ∀ x : Vec, (∑ l, x l)=1 → openTile a (offset i a) x → ¬openTile b (offset j b) x) :
    a+b≤1 := by
  by_contra! total
  let ε := (a+b-1)/3
  have ep : 0<ε := by dsimp [ε]; linarith
  let x := pt i j (1-a+ε) (1-b+ε) ε
  have ⟨xi,xj,xk⟩ := pt_values hij hik.symm hjk.symm (1-a+ε) (1-b+ε) ε
  have xs : (∑ l, x l)=1 := by rw [show x = _ from rfl,pt_sum hij]; dsimp [ε]; ring
  apply dis x xs
  · intro l
    apply mul_pos ha
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,offset,hij.symm,hik.symm,hjk.symm] <;> linarith
  · intro l
    apply mul_pos hb
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,offset,hij,hij.symm,hik.symm,hjk.symm] <;> linarith

private lemma increasing_labels (s : Fin 3 → ℝ) (inj : Function.Injective s) :
    ∃ i j k, i≠j ∧ i≠k ∧ j≠k ∧ s i<s j ∧ s j<s k := by
  have h01 := inj.ne (by decide : (0:Fin 3)≠1)
  have h02 := inj.ne (by decide : (0:Fin 3)≠2)
  have h12 := inj.ne (by decide : (1:Fin 3)≠2)
  rcases lt_or_gt_of_ne h01 with a|a <;> rcases lt_or_gt_of_ne h02 with b|b <;> rcases lt_or_gt_of_ne h12 with c|c
  all_goals first
    | exact ⟨0,1,2,by decide,by decide,by decide,a,c⟩
    | exact ⟨0,2,1,by decide,by decide,by decide,b,c⟩
    | exact ⟨1,0,2,by decide,by decide,by decide,a,b⟩
    | exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
    | exact ⟨2,0,1,by decide,by decide,by decide,b,a⟩
    | exact ⟨2,1,0,by decide,by decide,by decide,c,a⟩

open Set
private lemma separate_corner {n : ℕ} {t : Fin n → ℝ} {w : Fin n → Vec} {g m : Fin n} {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (_different : m≠g) (pg : 0<t g) (pm : 0<t m)
    (ws : (∑ l, w m l)=1-t m) (nn : ∀ l, 0≤w m l) (anch : w g = offset j (t g))
    (dis : ∀ x : Vec, (∑ l, x l)=1 → openTile (t m) (w m) x → ¬openTile (t g) (w g) x) : t g ≤ w m i+w m k := by
  by_contra! gap
  rw [sum_three hij hik hjk] at ws
  let M := max (w m j) (1-t g)
  have space : w m i+M+w m k < 1 := by
    rcases le_total (w m j) (1-t g) with h|h
    · simp [M,max_eq_right h];linarith
    · simp [M,max_eq_left h];linarith
  let ε := (1-(w m i+M+w m k))/3
  have ep : 0<ε := by dsimp [ε];linarith
  let x := pt i j (w m i+ε) (M+ε) (w m k+ε)
  have sum : (∑ l, x l)=1 := by rw [show x = _ from rfl,pt_sum hij];dsimp [ε];ring
  apply dis x sum
  · intro l; apply mul_pos pm
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,hij.symm,hik.symm,hjk.symm] <;> linarith [le_max_left (w m j) (1-t g)]
  · intro l; apply mul_pos pg
    rw [anch]
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,offset,hij,hij.symm,hik.symm,hjk.symm] <;> linarith [nn i,nn k,le_max_right (w m j) (1-t g)]
/-- A gap along the edge joining two corners must contain a positive-length side of a further upright tile. -/
private lemma gap_start {n : ℕ} {t : Fin n → ℝ} {w : Fin n → Vec} {g : Fin 3 → Fin n} {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (gap : t (g i)+t (g j)<1)
    (tn : ∀ m, t m≠0) (ws : ∀ m, (∑ l, w m l)=1-t m) (wb : ∀ m l, 0≤w m l ∧ 0≤w m l+t m)
    (positive : ∀ l, 0<t (g l)) (small : t (g k)<1) (loc : ∀ l, w (g l)=offset l (t (g l)))
    (cover : ∀ x : Vec, (∑ j, x j)=1 → (∀ j, 0≤x j) → ∃ m, closedTile (t m) (w m) x) 
    (dis : ∀ m l, m≠l → ∀ x : Vec, (∑ j, x j)=1 → openTile (t m) (w m) x → ¬openTile (t l) (w l) x) :
    ∃ m, (∀ l, m≠g l) ∧ 0<t m ∧ w m k=0 ∧ w m i=t (g j) := by
  classical
  let H := insert (1-t (g i)) ((Finset.univ.image (fun m => w m i)).filter (fun r => t (g j)<r))
  have upper : 1-t (g i) ∈ H := Finset.mem_insert_self _ _
  let E := H.min' ⟨_,upper⟩
  have lower : t (g j)<E := by
    have mem : E ∈ H := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp mem with h|h
    · rw [h]; linarith
    · exact (Finset.mem_filter.mp h).2
  have e_upper : E≤1-t (g i) := Finset.min'_le _ _ upper
  obtain ⟨q,⟨lq,qe⟩,avoid⟩ := (Ioo_infinite lower).exists_notMem_finite (finite_range (fun m => w m i))
  have uq := qe.trans_le e_upper
  have below (m) (le : w m i≤q) : w m i≤t (g j) := by
    by_contra! big
    have mem : w m i ∈ H := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m),big⟩)
    exact (not_lt_of_ge (Finset.min'_le H _ mem)) (le.trans_lt qe)
  let x := pt i j q (1-q) 0
  have ⟨xi,xj,xk⟩ := pt_values hij hik.symm hjk.symm q (1-q) 0
  have sum : (∑ l, x l)=1 := by rw [show x = _ from rfl,pt_sum hij];ring
  have nn (l) : 0≤x l := by
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> dsimp [x] <;> simp only [xi,xj,xk] <;> linarith [positive i,positive j]
  obtain ⟨m,hm⟩ := cover x sum nn
  have outside (l : Fin 3) : m≠g l := by
    rintro rfl
    have bad := nonneg_of_mul_nonneg_right (hm l) (positive l)
    rw [loc] at bad
    simp [offset] at bad
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp only [x,xi,xj,xk] at bad <;> linarith
  rcases lt_or_gt_of_ne (tn m) with neg|pos
  · have bi := nonpos_of_mul_nonneg_right (hm i) neg
    have bj := nonpos_of_mul_nonneg_right (hm j) neg
    simp only [x,xi,xj] at bi bj
    have s := ws m
    rw [sum_three hij hik hjk] at s
    exact (avoid ⟨m,by linarith [(wb m k).2]⟩).elim
  · have bk := nonneg_of_mul_nonneg_right (hm k) pos
    simp only [x,xk,zero_sub,Left.nonneg_neg_iff] at bk
    have zero := le_antisymm bk (wb m k).1
    have right := nonneg_of_mul_nonneg_right (hm i) pos
    simp only [x,xi] at right
    have left := separate_corner hij hik hjk (outside j) (positive j) pos (ws m) (fun l => (wb m l).1) (loc j) (dis m (g j) (outside j))
    rw [zero,add_zero] at left
    exact ⟨m,outside,pos,zero,le_antisymm (below m (by linarith)) left⟩
/-- A local two-sided cover forces a tile of the opposite sign through a generic point of an internal edge. -/
private lemma local_contact {n : ℕ} {t : Fin n → ℝ} {w : Fin n → Vec} {g : Fin n} {i j k : Fin 3} {K q ρ : ℝ}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (nz : ∀ m, t m≠0) (a : 0<t g)
    (qp : 0<q) (qa : q<t g) (avoid : q ∉ range (fun m => w m j-w g j)) (radius : 0<ρ)
    (total : (∑ l, w g l)=K-t g)
    (cover : ∀ r : ℝ, 0<r → r<ρ → ∃ m, closedTile (t m) (w m) (pt i j (w g i-r) (w g j+q) (w g k+t g-q+r)))
    (dis : ∀ m l, m≠l → ∀ x : Vec, (∑ j, x j)=K → openTile (t m) (w m) x → ¬openTile (t l) (w l) x) :
    ∃ m, t m<0 ∧ w m i=w g i ∧ closedTile (t m) (w m) (pt i j (w g i) (w g j+q) (w g k+t g-q)) := by
  classical
  let z (r : ℝ) := pt i j (w g i-r) (w g j+q) (w g k+t g-q+r)
  rw [sum_three hij hik hjk] at total
  have xs (r : ℝ) : (∑ l, z r l)=K := by rw [show z r = _ from rfl,pt_sum hij]; linarith
  have continuous_z (l : Fin 3) : Continuous (fun r => z r l) := by
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [z,pt,hij.symm,hik.symm,hjk.symm] <;> fun_prop
  let R := ⋃ m : {m : Fin n // m≠g}, {r : ℝ | closedTile (t m) (w m) (z r)}
  have cl : IsClosed R := by
    apply isClosed_iUnion_of_finite
    intro m
    change IsClosed {r : ℝ | ∀ l, 0 ≤ t m * (z r l-w m l)}
    simp only [ofPred_forall]; apply isClosed_iInter; intro l
    exact isClosed_le continuous_const (continuous_const.mul ((continuous_z l).sub continuous_const))
  have inc : Ioo 0 ρ ⊆ R := by
    rintro r ⟨rp,rb⟩
    obtain ⟨m,hm⟩ := cover r rp rb
    have ne : m≠g := by rintro rfl; have h := nonneg_of_mul_nonneg_right (hm i) a; simp [pt] at h; linarith
    exact mem_iUnion.mpr ⟨⟨m,ne⟩,hm⟩
  have h0 : (0:ℝ) ∈ R := closure_minimal inc cl (by rw [closure_Ioo (ne_of_lt radius)]; exact ⟨le_rfl,radius.le⟩)
  obtain ⟨⟨m,ne⟩,hm⟩ := mem_iUnion.mp h0
  change closedTile (t m) (w m) (z 0) at hm
  rcases lt_or_gt_of_ne (nz m) with down|up
  · have bi := nonpos_of_mul_nonneg_right (hm i) down
    have bj := nonpos_of_mul_nonneg_right (hm j) down
    have bk := nonpos_of_mul_nonneg_right (hm k) down
    simp [z,pt,hij.symm,hik.symm,hjk.symm] at bi bj bk
    refine ⟨m,down,?_,?_⟩
    swap
    · simpa [z] using hm
    by_contra neq
    have slack : 0 < w m i - w g i := by rcases lt_or_gt_of_ne neq with h|h <;> linarith
    let ε := min (w m i-w g i) (min q (t g-q))/4
    have ep : 0<ε := div_pos (lt_min slack (lt_min qp (sub_pos.mpr qa))) (by norm_num)
    have e1 := min_le_left (w m i-w g i) (min q (t g-q))
    have e2 := (min_le_right (w m i-w g i) (min q (t g-q))).trans (min_le_left _ _)
    have e3 := (min_le_right (w m i-w g i) (min q (t g-q))).trans (min_le_right _ _)
    let x := pt i j (w g i+2*ε) (w g j+q-ε) (w g k+t g-q-ε)
    have sum : (∑ l, x l)=K := by rw [show x = _ from rfl,pt_sum hij]; linarith
    apply dis g m ne.symm x sum
    · intro l; apply mul_pos a
      rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,hij.symm,hik.symm,hjk.symm] <;> dsimp [ε] at * <;> linarith
    · intro l; apply mul_pos_of_neg_of_neg down
      rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,hij.symm,hik.symm,hjk.symm] <;> dsimp [ε] at * <;> linarith
  · have bi := nonneg_of_mul_nonneg_right (hm i) up
    have bj := nonneg_of_mul_nonneg_right (hm j) up
    have bk := nonneg_of_mul_nonneg_right (hm k) up
    simp [z,pt,hij.symm,hik.symm,hjk.symm] at bi bj bk
    have slack : 0<w g j+q-w m j := by
      by_contra! small
      exact avoid ⟨m,by linarith⟩
    let ε := min (w g j+q-w m j) q /4
    have ep : 0<ε := div_pos (lt_min slack qp) (by norm_num)
    have e1 := min_le_left (w g j+q-w m j) q
    have e2 := min_le_right (w g j+q-w m j) q
    let x := pt i j (w g i+ε) (w g j+q-2*ε) (w g k+t g-q+ε)
    have sum : (∑ l, x l)=K := by rw [show x = _ from rfl,pt_sum hij]; linarith
    exfalso; apply dis g m ne.symm x sum
    · intro l; apply mul_pos a
      rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,hij.symm,hik.symm,hjk.symm] <;> dsimp [ε] at * <;> linarith
    · intro l; apply mul_pos up
      rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,hij.symm,hik.symm,hjk.symm] <;> dsimp [ε] at * <;> linarith

/-- Both endpoints of an internal side lie in a tile facing the other way on the same line. -/
private lemma facet_vertex {n : ℕ} {t : Fin n → ℝ} {w : Fin n → Vec} {g : Fin n} {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (nz : ∀ m, t m≠0) (internal : 0<w g i)
    (ws : ∀ m, (∑ l, w m l)=1-t m) (wb : ∀ m l, 0≤w m l ∧ 0≤w m l+t m)
    (cover : ∀ x : Vec, (∑ j, x j)=1 → (∀ j, 0≤x j) → ∃ m, closedTile (t m) (w m) x)
    (dis : ∀ m l, m≠l → ∀ x : Vec, (∑ j, x j)=1 → openTile (t m) (w m) x → ¬openTile (t l) (w l) x) :
    ∃ m, t m*t g<0 ∧ w m i=w g i ∧ closedTile (t m) (w m) (pt i j (w g i) (w g j) (w g k+t g)) := by
  classical
  let s : ℝ := if 0<t g then 1 else -1
  have sign : s=1 ∨ s= -1 := by dsimp [s];split <;> tauto
  have sn : s≠0 := by rcases sign with h|h <;> rw [h] <;> norm_num
  let D (m : Fin n) := s*t m
  let W (m : Fin n) (l : Fin 3) := s*w m l
  have up : 0<D g := by dsimp [D,s];split <;> simp_all [lt_of_le_of_ne]
  have dn (m) : D m≠0 := mul_ne_zero sn (nz m)
  have sum : (∑ l, W g l) = s-D g := by simp [W,D,←Finset.mul_sum,ws]; ring
  have fd (m l : Fin n) (ne : m≠l) (x : Vec) (sx : (∑ j, x j)=s) :
      openTile (D m) (W m) x → ¬ openTile (D l) (W l) x := by
    intro hm hl
    let y (j : Fin 3) := s*x j
    have ys : (∑ j, y j)=1 := by rw [show (∑ j, y j) = s*(∑ j,x j) from (Finset.mul_sum ..).symm,sx];rcases sign with h|h <;> rw [h] <;> norm_num
    have back (z : Fin n) (h : openTile (D z) (W z) x) : openTile (t z) (w z) y := by
      intro j
      have hh := h j
      rcases sign with hs|hs <;> simp [W,D,y,hs] at hh ⊢ <;> linarith
    exact dis m l ne y ys (back m hm) (back l hl)
  let edge (q : ℝ) := pt i j (W g i) (W g j+q) (W g k+D g-q)
  let A := ⋃ m : {m : Fin n // D m<0 ∧ W m i=W g i}, {q : ℝ | closedTile (D m) (W m) (edge q)}
  have cont (l : Fin 3) : Continuous (fun q => edge q l) := by
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [edge,pt,hij.symm,hik.symm,hjk.symm] <;> fun_prop
  have cl : IsClosed A := by
    apply isClosed_iUnion_of_finite;intro m
    change IsClosed {q : ℝ | ∀ l, 0≤D m * (edge q l-W m l)}
    simp only [ofPred_forall];apply isClosed_iInter;intro l
    exact isClosed_le continuous_const (continuous_const.mul ((cont l).sub continuous_const))
  have zero : (0:ℝ)∈A := by
    by_contra missed
    obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp cl.isOpen_compl 0 missed
    obtain ⟨q,⟨qp,qb⟩,avoid⟩ := (Ioo_infinite (lt_min up ep)).exists_notMem_finite (finite_range (fun m => W m j-W g j))
    have qa := qb.trans_le (min_le_left _ _)
    have qe := qb.trans_le (min_le_right _ _)
    have jpos : 0<s*(W g j+q) := by
      rcases sign with h|h <;> simp [W,D,h] at qa ⊢ <;> linarith [(wb g j).1,(wb g j).2]
    have kpos : 0<s*(W g k+D g-q) := by
      rcases sign with h|h <;> simp [W,D,h] at qa ⊢ <;> linarith [(wb g k).1,(wb g k).2]
    let ρ := min (w g i) (s*(W g k+D g-q))
    have rp : 0<ρ := lt_min internal kpos
    have fc (r : ℝ) (pos : 0<r) (bound : r<ρ) :
        ∃ m, closedTile (D m) (W m) (pt i j (W g i-r) (W g j+q) (W g k+D g-q+r)) := by
      let x := pt i j (W g i-r) (W g j+q) (W g k+D g-q+r)
      let y (l : Fin 3) := s*x l
      have sl := ws g
      rw [sum_three hij hik hjk] at sl
      have ys : (∑ l, y l)=1 := by
        rw [show (∑ l, y l) = s*(∑ l,x l) from (Finset.mul_sum ..).symm,show x = _ from rfl,pt_sum hij]
        rcases sign with h|h <;> simp [W,D,h] <;> linarith
      have bound₁ := bound.trans_le (min_le_left _ _)
      have bound₂ := bound.trans_le (min_le_right _ _)
      have nn (l : Fin 3) : 0≤y l := by
        rcases all_three hij hik hjk l with h|h|h <;> subst l <;> rcases sign with h|h <;>
          simp [y,x,pt,W,D,h,hij.symm,hik.symm,hjk.symm] at jpos kpos bound₂ ⊢ <;> linarith
      obtain ⟨m,hm⟩ := cover y ys nn
      refine ⟨m,fun l => ?_⟩
      have hh := hm l
      change 0≤D m*(x l-W m l)
      rcases sign with h|h <;> simp [W,D,y,h] at hh ⊢ <;> linarith
    obtain ⟨m,neg,eq,mem⟩ := local_contact hij hik hjk dn up qp qa avoid rp sum fc fd
    have inside : q∈A := mem_iUnion.mpr ⟨⟨m,neg,eq⟩,mem⟩
    exact sub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos qp] using qe) inside
  obtain ⟨⟨m,neg,eq⟩,mem⟩ := mem_iUnion.mp zero
  change closedTile (D m) (W m) (edge 0) at mem
  refine ⟨m,?_,?_,?_⟩
  · rcases sign with h|h <;> simp [D,h] at neg up <;> first | exact mul_neg_of_neg_of_pos neg up | exact mul_neg_of_pos_of_neg neg up
  · exact mul_left_cancel₀ sn eq
  · intro l
    have hh := mem l
    rcases all_three hij hik hjk l with e|e|e <;> subst l <;> rcases sign with h|h <;>
      simp [edge,pt,W,D,h,hij.symm,hik.symm,hjk.symm] at hh ⊢ <;> linarith

private structure BoundaryData {n : ℕ} (t : Fin n → ℝ) (w : Fin n → Vec) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i≠j
  ik : i≠k
  jk : j≠k
  a : Fin n
  b : Fin n
  c : Fin n
  u : Fin n
  v : Fin n
  p : Fin n
  q : Fin n
  r : Fin n
  labels : Function.Injective (![a,b,c,u,v,p,q,r] : Fin 8 → Fin n)
  a_pos : 0<t a
  ab : t a<t b
  bc : t b<t c
  loc_a : w a=offset i (t a)
  loc_b : w b=offset j (t b)
  loc_c : w c=offset k (t c)
  u_pos : 0<t u
  v_pos : 0<t v
  u_i : w u i=t b
  v_i : w v i=t c
  u_k : w u k=0
  v_j : w v j=0
  p_neg : t p<0
  q_neg : t q<0
  r_neg : t r<0
  p_i : w p i = 1-t a
  q_i : w q i = t b
  r_i : w r i = t c
  gap_ab : t a+t b<1
  gap_ac : t a+t c<1
  fit_bc : t b+t c≤1
  reverse_ac : ∃ m, m≠a ∧ m≠b ∧ m≠c ∧ 0<t m ∧ w m k=t a
  third_gap : t b+t c<1 → ∃ m, m≠a ∧ m≠b ∧ m≠c ∧ 0<t m ∧ w m i=0

private theorem boundary_data {n : ℕ} (two : 2≤n) (t : Fin n → ℝ) (w : Fin n → Vec)
    (nz : ∀ i, t i ≠ 0) (inj : Function.Injective t) (area : (∑ i, t i ^ 2) = 1)
    (sums : ∀ i, (∑ j, w i j) = 1 - t i) (bounds : ∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i)
    (cover : ∀ x : Vec, (∑ j, x j)=1 → (∀ j, 0≤x j) → ∃ m, closedTile (t m) (w m) x)
    (dis : ∀ m l, m≠l → ∀ x : Vec, (∑ j, x j)=1 → openTile (t m) (w m) x → ¬openTile (t l) (w l) x) : Nonempty (BoundaryData t w) := by
  classical
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  have small (i : Fin n) : t i < 1 := by
    obtain ⟨j,hji⟩ := exists_ne i
    have sub := Finset.single_le_sum (s := Finset.univ.erase i) (f := fun l => t l ^ 2)
      (fun l _ => sq_nonneg (t l)) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    have whole := Finset.sum_erase_add Finset.univ (fun l => t l ^ 2) (Finset.mem_univ i)
    nlinarith [sq_pos_of_ne_zero (nz j),sq_nonneg (t i-1)]
  have covered (i : Fin 3) : ∃ g, closedTile (t g) (w g) (corner i) := by
    apply cover
    · fin_cases i <;> simp [corner]
    · intro j; simp [corner]; split <;> norm_num
  choose g cg using covered
  have anc (i : Fin 3) := anchored (nz (g i)) (sums (g i)) (bounds (g i)) (cg i)
  have pos (i) := (anc i).1
  have loc (i) := (anc i).2
  have gi : Function.Injective g := by
    intro i j same
    by_contra ne
    have hh := cg j i
    rw [←same,loc] at hh
    have hbad := nonneg_of_mul_nonneg_right hh (pos i)
    simp [corner,offset,ne] at hbad
    linarith [small (g i)]
  obtain ⟨i,j,k,hij,hik,hjk,ab,bc⟩ := increasing_labels (fun l => t (g l)) (inj.comp gi)
  have fit : t (g j)+t (g k)≤1 := by
    apply sides_fit hjk hij.symm hik.symm (pos j) (pos k) (small _) (small _)
    simpa only [← loc] using dis (g j) (g k) (gi.ne hjk)
  have gap₁ : t (g i)+t (g j)<1 := by linarith
  have gap₂ : t (g i)+t (g k)<1 := by linarith
  obtain ⟨u,ue,up,uk,ui⟩ := gap_start hij hik hjk gap₁ nz sums bounds pos (small _) loc cover dis
  obtain ⟨v,ve,vp,vj,vi⟩ := gap_start hik hij hjk.symm gap₂ nz sums bounds pos (small _) loc cover dis
  have uv : u≠v := by intro eq; rw [eq,vi] at ui; linarith
  have wa : w (g i) i = 1-t (g i) := by simp [loc,offset]
  have facing (m : Fin n) (up : 0<t m) (inside : 0<w m i) :
      ∃ l, t l<0 ∧ w l i=w m i := by
    obtain ⟨l,opposite,line,_⟩ := facet_vertex hij hik hjk nz inside sums bounds cover dis
    exact ⟨l,neg_of_mul_neg_left opposite up.le,line⟩
  obtain ⟨p,pn,pi⟩ := facing (g i) (pos i) (wa ▸ sub_pos.mpr (small _))
  obtain ⟨q,qn,qi⟩ := facing u up (ui ▸ pos j)
  obtain ⟨r,rn,ri⟩ := facing v vp (vi ▸ pos k)
  rw [wa] at pi; rw [ui] at qi;rw [vi] at ri
  have pq : p≠q := by intro eq; rw [eq,qi] at pi; linarith
  have pr : p≠r := by intro eq; rw [eq,ri] at pi; linarith
  have qr : q≠r := by intro eq; rw [eq,ri] at qi; linarith
  have sep {l m : Fin n} (hl : 0<t l) (hm : t m<0) : l≠m := fun eq => (not_lt_of_ge (eq ▸ hl.le)) hm
  have nod : Function.Injective (![g i,g j,g k,u,v,p,q,r] : Fin 8 → Fin n) := by
    apply List.nodup_ofFn.mp
    change [g i,g j,g k,u,v,p,q,r].Nodup
    simp [gi.ne hij,gi.ne hik,gi.ne hjk,(ue i).symm,(ue j).symm,(ue k).symm,(ve i).symm,(ve j).symm,(ve k).symm,uv,pq,pr,qr,
      sep (pos i) pn,sep (pos i) qn,sep (pos i) rn,sep (pos j) pn,sep (pos j) qn,sep (pos j) rn,
      sep (pos k) pn,sep (pos k) qn,sep (pos k) rn,sep up pn,sep up qn,sep up rn,sep vp pn,sep vp qn,sep vp rn]
  obtain ⟨z,ze,zp,_,zk⟩ := gap_start hik.symm hjk.symm hij (by linarith : t (g k)+t (g i)<1) nz sums bounds pos (small _) loc cover dis
  refine ⟨⟨i,j,k,hij,hik,hjk,g i,g j,g k,u,v,p,q,r,nod,pos i,ab,bc,loc i,loc j,loc k,up,vp,ui,vi,uk,vj,pn,qn,rn,pi,qi,ri,gap₁,gap₂,fit,⟨z,ze i,ze j,ze k,zp,zk⟩,?_⟩⟩
  intro gap
  obtain ⟨z,ze,zp,zi,_⟩ := gap_start hjk hij.symm hik.symm gap nz sums bounds pos (small _) loc cover dis
  exact ⟨z,ze i,ze j,ze k,zp,zi⟩

private theorem boundary_card {n : ℕ} {t : Fin n → ℝ} {w : Fin n → Vec} (data : BoundaryData t w) : 8≤n := by
  simpa using Fintype.card_le_of_injective _ data.labels


/-- With eight labels all the tiles have been identified.  The side of the
boundary tile at level t b and the side facing it must then have the same two
endpoints.  One of those endpoints forces a repeated upright side length. -/
private theorem eight_impossible {t : Fin 8 → ℝ} {w : Fin 8 → Vec} (d : BoundaryData t w)
    (nz : ∀ m, t m≠0) (inj : Function.Injective t) (sums : ∀ m, (∑ l, w m l)=1-t m)
    (bounds : ∀ m l, 0≤w m l ∧ 0≤w m l+t m)
    (cover : ∀ x : Vec, (∑ j, x j)=1 → (∀ j, 0≤x j) → ∃ m, closedTile (t m) (w m) x)
    (dis : ∀ m l, m≠l → ∀ x : Vec, (∑ j, x j)=1 → openTile (t m) (w m) x → ¬openTile (t l) (w l) x) : False := by
  classical
  have all (m : Fin 8) : m=d.a ∨ m=d.b ∨ m=d.c ∨ m=d.u ∨ m=d.v ∨ m=d.p ∨ m=d.q ∨ m=d.r := by
    obtain ⟨z,h⟩ := Finite.surjective_of_injective d.labels m
    fin_cases z <;> dsimp at h <;> tauto
  have bp := d.a_pos.trans d.ab
  have cp := bp.trans d.bc
  have ups (m : Fin 8) (hm : 0<t m) : m=d.a ∨ m=d.b ∨ m=d.c ∨ m=d.u ∨ m=d.v := by
    rcases all m with h|h|h|h|h|h|h|h <;> first | tauto | (rw [h] at hm; linarith [d.p_neg,d.q_neg,d.r_neg])
  have downs (m : Fin 8) (hm : t m<0) : m=d.p ∨ m=d.q ∨ m=d.r := by
    rcases all m with h|h|h|h|h|h|h|h <;> first | tauto | (rw [h] at hm; linarith [d.a_pos,d.u_pos,d.v_pos])
  have fit_eq : t d.b+t d.c=1 := by
    apply le_antisymm d.fit_bc
    by_contra! gap
    obtain ⟨m,ma,mb,mc,mp,mi⟩ := d.third_gap gap
    rcases ups m mp with h|h|h|h|h
    · exact ma h
    · exact mb h
    · exact mc h
    · rw [h,d.u_i] at mi; linarith
    · rw [h,d.v_i] at mi; linarith
  have vk : w d.v d.k=t d.a := by
    obtain ⟨m,ma,mb,mc,mp,mk⟩ := d.reverse_ac
    rcases ups m mp with h|h|h|h|h
    · exact (ma h).elim
    · exact (mb h).elim
    · exact (mc h).elim
    · rw [h,d.u_k] at mk; linarith [d.a_pos]
    · simpa only [h] using mk
  have negative_at_b (m : Fin 8) (hm : t m<0) (hi : w m d.i=t d.b) : m=d.q := by
    rcases downs m hm with h|h|h
    · rw [h,d.p_i] at hi; linarith [d.gap_ab]
    · exact h
    · rw [h,d.r_i] at hi; linarith [d.bc]
  have positive_at_b (m : Fin 8) (hm : 0<t m) (hi : w m d.i=t d.b) : m=d.u := by
    rcases ups m hm with h|h|h|h|h
    · rw [h,d.loc_a] at hi; simp [offset] at hi; linarith [d.gap_ab]
    · rw [h,d.loc_b] at hi; simp [offset,d.ij] at hi; linarith
    · rw [h,d.loc_c] at hi; simp [offset,d.ik] at hi; linarith
    · exact h
    · rw [h,d.v_i] at hi; linarith [d.bc]
  have uq : t d.u≤w d.q d.k := by
    obtain ⟨m,opposite,level,mem⟩ := facet_vertex d.ij d.ik d.jk nz (d.u_i ▸ bp) sums bounds cover dis
    have neg : t m<0 := neg_of_mul_neg_left opposite d.u_pos.le
    have eq := negative_at_b m neg (level.trans d.u_i)
    have at_k := nonpos_of_mul_nonneg_right (mem d.k) neg
    rw [eq] at at_k
    simp [pt,d.ik.symm,d.jk.symm,d.u_k] at at_k
    linarith
  have qu : w d.q d.k≤t d.u := by
    obtain ⟨m,opposite,level,mem⟩ := facet_vertex d.ik d.ij d.jk.symm nz (d.q_i ▸ bp) sums bounds cover dis
    have pos : 0<t m := pos_of_mul_neg_left opposite d.q_neg.le
    have eq := positive_at_b m pos (level.trans d.q_i)
    rw [eq] at mem
    let x := pt d.i d.k (w d.q d.i) (w d.q d.k) (w d.q d.j+t d.q)
    have xs : (∑ l, x l)=1 := by
      have s := sums d.q
      rw [sum_three d.ik d.ij d.jk.symm] at s
      rw [show x = _ from rfl,pt_sum d.ik]; linarith
    have nn (l : Fin 3) : 0≤x l-w d.u l := nonneg_of_mul_nonneg_right (mem l) d.u_pos
    have le := Finset.single_le_sum (s := Finset.univ) (f := fun l => x l-w d.u l)
      (fun l _ => nn l) (Finset.mem_univ d.k)
    rw [Finset.sum_sub_distrib,xs,sums,d.u_k] at le
    simp [x,pt,d.ik.symm] at le
    linarith
  have qk := le_antisymm qu uq
  obtain ⟨m,opposite,level,_⟩ := facet_vertex d.ik.symm d.jk.symm d.ij nz (qk ▸ d.u_pos) sums bounds cover dis
  have pos : 0<t m := pos_of_mul_neg_left opposite d.q_neg.le
  rw [qk] at level
  have ua : d.u≠d.a := d.labels.ne (show (3:Fin 8)≠0 by decide)
  have ub : d.u≠d.b := d.labels.ne (show (3:Fin 8)≠1 by decide)
  rcases ups m pos with h|h|h|h|h
  · rw [h,d.loc_a] at level; simp [offset,d.ik.symm] at level; linarith [d.u_pos]
  · rw [h,d.loc_b] at level; simp [offset,d.jk.symm] at level; linarith [d.u_pos]
  · rw [h,d.loc_c] at level; simp [offset] at level; exact ub (inj (by linarith))
  · rw [h,d.u_k] at level; linarith [d.u_pos]
  · rw [h,vk] at level; exact ua (inj level.symm)

end SmallDissection

theorem OMA.solution : OMA.R_oeis_a290653_R1.H1 := by
  intro n two eight tiling
  obtain ⟨t,w,nz,inj,area,sums,bounds,cover,dis⟩ := normalize_dissection n tiling
  obtain ⟨d⟩ := SmallDissection.boundary_data two t w nz inj area sums bounds cover dis
  have lower := SmallDissection.boundary_card d
  obtain rfl : n=8 := by omega
  exact SmallDissection.eight_impossible d nz inj sums bounds cover dis
