import FormalConjectures.ErdosProblems.«910»
import Mathlib

/-! A reduction of Erdős 910(ii) by the geometry of subspaces of X.
Small metric spheres give an intrinsic dimension bound. A countable dense connected network of
polygonal paths meets spheres countably, which proves the strong polygonally connected case.
The compact case in H1 is the geometric input from Bing, higher-dimensional hereditarily
indecomposable continua, Theorem 5 (1951), and the disjoint dense composants theorem.
H2 concerns spaces whose compact and polygonally connected subspaces all have dimension at most one.
The dense-core counting observation is also credited to lefttosolver's note 458362. -/

open Set Metric Cardinal TopologicalSpace AffineSubspace EuclideanGeometry
open scoped Cardinal
namespace OMA.R_Erdos910_erdos_910_parts_ii_R2
private theorem missing_radius {X : Type} [PseudoMetricSpace X] (x : X) (low : #X < 𝔠)
    {ε : ℝ} (pos : 0 < ε) : ∃ r ∈ Ioo 0 ε, sphere x r = ∅ := by
  have small : #(Set.range (fun y : X => dist y x)) < 𝔠 := Cardinal.mk_range_le.trans_lt low
  have missing : ¬ Set.Ioo 0 ε ⊆ Set.range (fun y : X => dist y x) := by
    intro sub
    have bad := Cardinal.mk_le_mk_of_subset sub
    rw [Cardinal.mk_Ioo_real pos] at bad
    exact small.not_ge bad
  obtain ⟨r, hr, outside⟩ := Set.not_subset.mp missing
  refine ⟨r, hr, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro y hy
  exact outside ⟨y,hy⟩

/-- A metric space with fewer than continuum many points has small inductive dimension at most zero. -/
private theorem small_space_dimension_zero {X : Type} [PseudoMetricSpace X] (low : #X < 𝔠) :
    HasSmallInductiveDimensionLE X 0 := by
  apply HasSmallInductiveDimensionLT.succ 0 {u | IsClopen u}
  · apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => hu.isOpen)
    intro x u hx hu
    obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp hu x hx
    obtain ⟨r,hr,empty⟩ := missing_radius x low pos
    have frontier_empty : frontier (ball x r) = ∅ :=
      Set.subset_empty_iff.mp (Metric.frontier_ball_subset_sphere.trans (le_of_eq empty))
    exact ⟨ball x r,isClopen_iff_frontier_eq_empty.mpr frontier_empty,
      mem_ball_self hr.1,(ball_subset_ball hr.2.le).trans sub⟩
  · intro U hU
    rw [hasSmallInductiveDimensionLT_zero_iff, isClopen_iff_frontier_eq_empty.mp hU]
    infer_instance

/-- If every metric sphere has fewer than continuum many points, the space has dimension at most one. -/
private theorem small_spheres_dimension_le_one {X : Type} [PseudoMetricSpace X]
    (small : ∀ x : X, ∀ r : ℝ, #(sphere x r) < 𝔠) : smallInductiveDimension X ≤ 1 := by
  apply (smallInductiveDimension_le_iff (n := 1)).2
  apply HasSmallInductiveDimensionLT.succ 1 {u | ∃ x : X, ∃ r : ℝ, u = ball x r}
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x,r,rfl⟩
      exact isOpen_ball
    · intro x u hx hu
      obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp hu x hx
      exact ⟨ball x r,⟨x,r,rfl⟩,mem_ball_self pos,sub⟩
  · rintro _ ⟨x,r,rfl⟩
    exact small_space_dimension_zero ((Cardinal.mk_le_mk_of_subset
      (Metric.frontier_ball_subset_sphere (x := x) (ε := r))).trans_lt (small x r))

/-- A dimension greater than one forces a continuum-sized metric sphere. -/
private theorem large_sphere_of_dimension {X : Type} [PseudoMetricSpace X]
    (dim : 1 < smallInductiveDimension X) : ∃ x : X, ∃ r : ℝ, 𝔠 ≤ #(sphere x r) := by
  by_contra! small
  exact dim.not_ge (small_spheres_dimension_le_one small)

/-- A continuum-sized sphere leaves at least continuum many points outside a set
whose intersection with that sphere has smaller cardinality. -/
private theorem large_remainder {X : Type} {S D : Set X}
    (large : 𝔠 ≤ #S) (thin : #(S ∩ D : Set X) < 𝔠) : 𝔠 ≤ #(S \ D : Set X) := by
  by_contra! h
  have total := Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le thin h
  have parts : (S ∩ D) ∪ (S \ D) = S := by ext x; by_cases x ∈ D <;> simp_all
  have upper := Cardinal.mk_union_le (S ∩ D) (S \ D)
  rw [parts] at upper
  exact large.not_gt (upper.trans_lt total)

/-- Adjoining arbitrary subsets of K to D gives distinct connected subsets of the
ambient target whenever K lies in the closure of D. -/
private theorem selections_inside {E : Type} [TopologicalSpace E] {D K X : Set E}
    (inD : D ⊆ X) (inK : K ⊆ X) (conn : IsConnected D) (limit : K ⊆ closure D)
    (two : D.Nontrivial) (apart : Disjoint D K) (size : 𝔠 ≤ #K) :
    2 ^ 𝔠 ≤ #({Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) := by
  let f (T : Set K) : {Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    ⟨D ∪ Subtype.val '' T, Set.union_subset inD (by rintro _ ⟨y,_,rfl⟩; exact inK y.property),
      conn.subset_closure subset_union_left (Set.union_subset subset_closure
        (by rintro _ ⟨y,_,rfl⟩; exact limit y.property)),two.mono subset_union_left⟩
  have inj : Function.Injective f := by
    intro U V equal
    have eq : D ∪ Subtype.val '' U = D ∪ Subtype.val '' V := congrArg Subtype.val equal
    ext z
    have outside : z.val ∉ D := fun hz => (Set.disjoint_left.mp apart hz z.property).elim
    have hz := Set.ext_iff.mp eq z.val
    simpa [outside] using hz
  calc
    2 ^ 𝔠 ≤ 2 ^ #K := Cardinal.power_le_power_left two_ne_zero size
    _ = #(Set K) := Cardinal.mk_set.symm
    _ ≤ _ := Cardinal.mk_le_of_injective inj

/-- Intrinsic dense-core counting as a special case. -/
private theorem connected_family_from_remainder {X : Type} [TopologicalSpace X] {D K : Set X}
    (conn : IsConnected D) (dense : Dense D) (two : D.Nontrivial)
    (apart : Disjoint D K) (size : 𝔠 ≤ #K) :
    2 ^ 𝔠 ≤ #({Y : Set X | IsConnected Y ∧ Y.Nontrivial}) := by
  have h := selections_inside (Set.subset_univ D) (Set.subset_univ K) conn
    (by rw [dense.closure_eq]; exact subset_univ _) two apart size
  exact h.trans (Cardinal.mk_le_mk_of_subset (fun _ hY => hY.2))

/-- A dense connected set with small sphere intersections suffices for the full
power-set lower bound in every metric space of intrinsic dimension greater than one. -/
private theorem dense_small_slices {X : Type} [MetricSpace X] {D : Set X}
    (conn : IsConnected D) (dense : Dense D)
    (thin : ∀ x : X, ∀ r : ℝ, #(sphere x r ∩ D : Set X) < 𝔠)
    (dim : 1 < smallInductiveDimension X) :
    2 ^ 𝔠 ≤ #({Y : Set X | IsConnected Y ∧ Y.Nontrivial}) := by
  obtain ⟨x,r,large⟩ := large_sphere_of_dimension dim
  have ntr : Nontrivial X := Cardinal.one_lt_iff_nontrivial.mp
    ((Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).trans_le
      (large.trans (Cardinal.mk_set_le _)))
  have two : D.Nontrivial := by
    by_contra h
    have sub : D.Subsingleton := Set.not_nontrivial_iff.mp h
    have full : D = Set.univ := sub.isClosed.closure_eq.symm.trans dense.closure_eq
    exact sub.not_nontrivial (full ▸ Set.nontrivial_univ)
  exact connected_family_from_remainder conn dense two
    (Set.disjoint_left.mpr (fun _ hd hk => hk.2 hd)) (large_remainder large (thin x r))

/-- Carry the intrinsic family to the ambient Euclidean formulation without losing subsets. -/
private theorem ambient_family {E : Type} [TopologicalSpace E] (X : Set E) :
    #({Y : Set X | IsConnected Y ∧ Y.Nontrivial}) ≤
      #({Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) := by
  let f (Y : {Y : Set X | IsConnected Y ∧ Y.Nontrivial}) :
      {Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    ⟨Subtype.val '' Y.val,by rintro _ ⟨y,_,rfl⟩; exact y.property,
      Y.property.1.image _ continuous_subtype_val.continuousOn,by
        obtain ⟨u,hu,v,hv,ne⟩ := Y.property.2
        exact ⟨u.val,⟨u,hu,rfl⟩,v.val,⟨v,hv,rfl⟩,fun h => ne (Subtype.ext h)⟩⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro U V eq
  apply Subtype.ext
  exact (Set.image_injective.mpr Subtype.val_injective) (congrArg Subtype.val eq)

/-- A sphere meets any affine line in a finite set, also for a zero radius
or a line specified by coincident endpoints. -/
private theorem line_inter_sphere_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (r : ℝ) :
    ((line[ℝ, a, b] : Set E) ∩ Metric.sphere c r).Finite := by
  classical
  let s : Sphere E := ⟨c, r⟩
  by_cases h : ((line[ℝ, a, b] : Set E) ∩ Metric.sphere c r).Nontrivial
  · obtain ⟨p, hp, q, hq, hpq⟩ := h
    have line_eq := affineSpan_pair_eq_of_mem_of_mem_of_ne hp.1 hq.1 hpq
    refine ((Set.finite_singleton (s.secondInter p (q -ᵥ p))).insert p).subset ?_
    intro y hy
    have line_y : y ∈ line[ℝ, p, q] := line_eq ▸ hy.1
    exact (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (p := p) (q := q)
      hp.2 line_y).mpr hy.2
  · exact (Set.not_nontrivial_iff.mp h).finite

/-- Each closed straight segment meets a sphere in finitely many points. -/
private theorem segment_inter_sphere_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (r : ℝ) :
    (segment ℝ a b ∩ Metric.sphere c r).Finite := by
  apply (line_inter_sphere_finite a b c r).subset
  exact Set.inter_subset_inter_left _
    ((line[ℝ, a, b]).convex.segment_subset
      (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b))

/-- A countable family of straight segments has a countable intersection with every sphere. -/
private theorem segments_inter_sphere_countable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Countable ι]
    (a b : ι → E) (c : E) (r : ℝ) :
    ((⋃ i, segment ℝ (a i) (b i)) ∩ Metric.sphere c r).Countable := by
  rw [Set.iUnion_inter]
  exact Set.countable_iUnion (fun i => (segment_inter_sphere_finite (a i) (b i) c r).countable)

/-- A polygonal chain can be realized inside its ambient set by a connected
set with at most countable intersection with any sphere. -/
private theorem chain_network {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} (p x : X)
    (chain : Relation.ReflTransGen (fun a b : X => segment ℝ (a : E) b ⊆ X) p x) :
    ∃ S : Set E, S ⊆ X ∧ (p : E) ∈ S ∧ (x : E) ∈ S ∧ IsConnected S ∧
      ∀ c : E, ∀ r : ℝ, (Metric.sphere c r ∩ S).Countable := by
  induction chain with
  | refl =>
    refine ⟨{(p : E)}, Set.singleton_subset_iff.mpr p.property, rfl, rfl,
      isConnected_singleton, fun _ _ => ?_⟩
    exact (Set.countable_singleton _).mono Set.inter_subset_right
  | @tail a b _ hab ih =>
    obtain ⟨S, inside, hp, ha, conn, small⟩ := ih
    have ha' : (a : E) ∈ segment ℝ (a : E) b := left_mem_segment ℝ _ _
    have hb' : (b : E) ∈ segment ℝ (a : E) b := right_mem_segment ℝ _ _
    refine ⟨S ∪ segment ℝ (a : E) b, Set.union_subset inside hab, Or.inl hp,
      Or.inr hb', IsConnected.union ⟨a, ha, ha'⟩ conn
        ((convex_segment (𝕜 := ℝ) (a : E) b).isConnected ⟨a, ha'⟩), fun c r => ?_⟩
    rw [Set.inter_union_distrib_left, Set.inter_comm _ (segment ℝ (a : E) b)]
    exact (small c r).union ((segment_inter_sphere_finite (a : E) b c r).countable)

/-- A separable subset joined to an anchor by straight segment chains has a
dense connected subset meeting every intrinsic metric sphere countably. -/
private theorem polygonal_network {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} [SeparableSpace X] (p : X)
    (chains : ∀ x : X,
      Relation.ReflTransGen (fun a b : X => segment ℝ (a : E) b ⊆ X) p x) :
    ∃ D : Set X, Dense D ∧ IsConnected D ∧
      ∀ c : X, ∀ r : ℝ, (Metric.sphere c r ∩ D).Countable := by
  classical
  obtain ⟨A, countable, dense⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable A := countable.to_subtype
  let : Nonempty X := ⟨p⟩
  obtain ⟨a, ha⟩ := dense.nonempty
  choose S inside start finish conn small using
    fun i : A => chain_network p i.val (chains i.val)
  let U : Set E := ⋃ i : A, S i
  have UX : U ⊆ X := Set.iUnion_subset inside
  let D : Set X := Subtype.val ⁻¹' U
  have AD : A ⊆ D := fun x hx => Set.mem_iUnion_of_mem ⟨x, hx⟩ (finish ⟨x, hx⟩)
  refine ⟨D, dense.mono AD, ⟨⟨a, AD ha⟩, ?_⟩, fun c r => ?_⟩
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have img : Subtype.val '' D = U := by
      change Subtype.val '' ((Subtype.val : X → E) ⁻¹' U) = U
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr UX]
    rw [img]
    exact isPreconnected_iUnion ⟨(p : E), Set.mem_iInter.mpr start⟩
      (fun i => (conn i).isPreconnected)
  · have amb : (Metric.sphere (c : E) r ∩ U).Countable := by
      change (Metric.sphere (c : E) r ∩ ⋃ i : A, S i).Countable
      rw [Set.inter_iUnion]
      exact Set.countable_iUnion fun i => small i c r
    exact amb.preimage Subtype.val_injective

private theorem polygonal_family {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} [SeparableSpace X] (p : X)
    (chains : ∀ x : X, Relation.ReflTransGen (fun a b : X => segment ℝ (a : E) b ⊆ X) p x)
    (dim : 1 < smallInductiveDimension X) :
    2 ^ 𝔠 ≤ #({Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) := by
  obtain ⟨D,dense,conn,thin⟩ := polygonal_network p chains
  have bound := dense_small_slices conn dense (fun x r =>
    (Cardinal.le_aleph0_iff_set_countable.mpr (thin x r)).trans_lt Cardinal.aleph0_lt_continuum) dim
  exact bound.trans (ambient_family X)

/-- A single high-dimensional polygonally connected subspace suffices, including when X has
empty interior. No dimension or connectedness assumption on the containing set is needed. -/
private theorem polygonal_subspace {n : ℕ} {X Z : Set (EuclideanSpace ℝ (Fin n))}
    (inside : Z ⊆ X) (p : Z)
    (chains : ∀ z : Z, Relation.ReflTransGen (fun a b : Z => segment ℝ (a : EuclideanSpace ℝ (Fin n)) b ⊆ Z) p z)
    (dim : 1 < smallInductiveDimension Z) :
    2 ^ 𝔠 ≤ #({Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) := by
  apply (polygonal_family p chains dim).trans
  exact Cardinal.mk_le_mk_of_subset (fun _ h => ⟨h.1.trans inside,h.2⟩)

private theorem connected_set_large {E : Type} [MetricSpace E] {B : Set E}
    (connected : IsConnected B) (two : B.Nontrivial) : 𝔠 ≤ #B := by
  obtain ⟨u,hu,v,hv,diff⟩ := two
  let f := fun p : E => dist u p
  have zero : (0 : ℝ) ∈ f '' B := ⟨u,hu,dist_self _⟩
  have endpoint : dist u v ∈ f '' B := ⟨v,hv,rfl⟩
  have continuous : Continuous f := continuous_const.dist continuous_id
  have interval := (connected.image f continuous.continuousOn).isPreconnected.Icc_subset zero endpoint
  calc
    𝔠 = #(Icc 0 (dist u v)) := (Cardinal.mk_Icc_real (dist_pos.mpr diff)).symm
    _ ≤ #(f '' B) := Cardinal.mk_le_mk_of_subset interval
    _ ≤ #B := Cardinal.mk_image_le

/-- In an indecomposable metric continuum, two distinct composants furnish A and B. -/
private theorem two_connected_subsets {E : Type} [MetricSpace E] {A B X : Set E}
    (inA : A ⊆ X) (inB : B ⊆ X) (cA : IsConnected A) (cB : IsConnected B)
    (nA : A.Nontrivial) (nB : B.Nontrivial) (apart : Disjoint A B) (limit : B ⊆ closure A) :
    2 ^ 𝔠 ≤ #({Y : Set E | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) :=
  selections_inside inA inB cA limit nA apart (connected_set_large cB nB)

/-- The compact geometric ingredient. A and B can be taken as distinct composants of
an indecomposable subcontinuum of a high-dimensional component of K. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → 1 < smallInductiveDimension K →
    ∃ A B : Set (EuclideanSpace ℝ (Fin n)), A ⊆ K ∧ B ⊆ K ∧ IsConnected A ∧ IsConnected B ∧
      A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧ B ⊆ closure A

/-- The remaining case excludes all high-dimensional compact and polygonally connected subspaces. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → 1 < smallInductiveDimension X →
    (∀ K ⊆ X, IsCompact K → smallInductiveDimension K ≤ 1) →
    (∀ Z ⊆ X, ∀ p : Z, (∀ z : Z, Relation.ReflTransGen
      (fun a b : Z => segment ℝ (a : EuclideanSpace ℝ (Fin n)) b ⊆ Z) p z) →
        smallInductiveDimension Z ≤ 1) →
    𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}

theorem main : H1 → H2 → type_of% @Erdos910.erdos_910.parts.ii := by
  intro compact_case residual n X cX dimX
  by_cases compact_low : ∀ K ⊆ X, IsCompact K → smallInductiveDimension K ≤ 1
  · by_cases polygonal_low : ∀ Z ⊆ X, ∀ p : Z, (∀ z : Z, Relation.ReflTransGen
        (fun a b : Z => segment ℝ (a : EuclideanSpace ℝ (Fin n)) b ⊆ Z) p z) →
          smallInductiveDimension Z ≤ 1
    · exact residual n X cX dimX compact_low polygonal_low
    · push Not at polygonal_low
      obtain ⟨Z,inZ,p,chains,dimZ⟩ := polygonal_low
      exact (Cardinal.cantor 𝔠).trans_le (polygonal_subspace inZ p chains dimZ)
  · push Not at compact_low
    obtain ⟨K,inK,compact,dimK⟩ := compact_low
    obtain ⟨A,B,inA,inB,cA,cB,nA,nB,apart,limit⟩ := compact_case n K compact dimK
    exact (Cardinal.cantor 𝔠).trans_le
      (two_connected_subsets (inA.trans inK) (inB.trans inK) cA cB nA nB apart limit)

end OMA.R_Erdos910_erdos_910_parts_ii_R2
