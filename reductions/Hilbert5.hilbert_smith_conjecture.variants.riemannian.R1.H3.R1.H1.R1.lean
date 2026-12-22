import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.LocalAtTarget

/-!
# The totally disconnected case of compact normal Lie approximation
Credit: @Oceanswave

We prove van Dantzig's compact open subgroup theorem by taking the left
translation stabilizer of a compact open neighborhood. A compact totally
disconnected group has open normal subgroups arbitrarily close to the
identity. Its corresponding discrete quotients are zero-dimensional Lie
groups. For every locally compact Hausdorff group we construct an open subgroup
with compact component space. The analytic inputs are compact Lie approximation
and its noncompact almost connected counterpart. Earlier team notes by
@anywheredoor record the stabilizer argument and the component quotient.
Reference: Terence Tao, *Hilbert's Fifth Problem and Related Topics*, §1.6.
-/
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1
open Set Filter Topology
open scoped Pointwise

private lemma compact_open_subgroup {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (U : Set G) (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ (H : Set G) ⊆ U := by
  obtain ⟨C,hC,hi,hCU⟩ := exists_compact_subset hU h1
  obtain ⟨W,hw,h1W,hWC⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open hi isOpen_interior
  have cl : IsClopen W := hw
  have wc := hWC.trans interior_subset
  have compact := hC.of_isClosed_subset cl.1 wc
  obtain ⟨A,B,hA,_,h1A,hWB,hab⟩ := generalized_tube_lemma (isCompact_singleton (x := (1:G)))
    compact (cl.2.preimage continuous_mul) (by rintro ⟨a,b⟩ ⟨ha,hb⟩; have ea : a=1 := ha; subst a; simpa using hb)
  have acts {a : G} (ha : a ∈ A) {b : G} (hb : b ∈ W) : a*b ∈ W := @hab (a,b) ⟨ha,hWB hb⟩
  let H := MulAction.stabilizer G W
  have hopen : IsOpen (H : Set G) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset ((hA.inter (hA.preimage continuous_inv)).mem_nhds
      (show (1:G) ∈ A ∩ (fun x : G => x⁻¹) ⁻¹' A from ⟨h1A (by simp),by simpa using h1A (by simp)⟩))
    intro a ha
    apply MulAction.mem_stabilizer_iff.mpr
    apply Set.Subset.antisymm
    · rintro _ ⟨b,hb,rfl⟩
      exact acts ha.1 hb
    · intro b hb
      exact ⟨a⁻¹*b,acts ha.2 hb,by simp [smul_eq_mul]⟩
  let J : OpenSubgroup G := ⟨H,hopen⟩
  have sub : (J : Set G) ⊆ W := by
    intro a ha
    have h := MulAction.mem_stabilizer_iff.mp (show a ∈ H from ha)
    have hw' : a • (1:G) ∈ a • W := ⟨1,h1W,rfl⟩
    simpa [h,smul_eq_mul] using hw'
  exact ⟨J,compact.of_isClosed_subset J.isClosed sub,sub.trans (wc.trans hCU)⟩

private lemma disconnected_case (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ V : Set G, IsOpen V → 1 ∈ V →
      ∃ (K : Subgroup H) (_ : K.Normal), IsCompact (K : Set H) ∧
        (((↑) : H → G) '' (K : Set H)) ⊆ V ∧ AdmitsLieGroupStructure (H ⧸ K) := by
  obtain ⟨H,hc,_⟩ := compact_open_subgroup (Set.univ : Set G) isOpen_univ (Set.mem_univ 1)
  let L := H.toSubgroup
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hc
  refine ⟨L,H.isOpen,?_⟩
  intro V hv h1
  obtain ⟨K,hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hv.preimage (continuous_subtype_val : Continuous ((↑) : L → G))) (show (1:L) ∈ _ from h1)
  letI : DiscreteTopology (L ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  exact ⟨K.toSubgroup,K.isNormal',K.toOpenSubgroup.isClosed.isCompact,
    fun _ ⟨_,hx,eq⟩ => eq ▸ hK hx,admitsLieGroupStructure_of_discreteTopology⟩

private lemma connected_fibers {A B : Type} [Group A] [Group B] [TopologicalSpace A]
    [IsTopologicalGroup A] (f : A →* B) (onto : Function.Surjective f)
    (hk : IsConnected (f.ker : Set A)) (b : B) : IsConnected (f ⁻¹' {b}) := by
  obtain ⟨a,rfl⟩ := onto b
  have eq : (fun z : A => a*z) '' (f.ker : Set A) = f ⁻¹' {f a} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change f (a*z) = f a
      simp [map_mul,show f z = 1 from hz]
    · intro hx
      change f x = f a at hx
      exact ⟨a⁻¹*x,by change f (a⁻¹*x) = 1; simp [hx],by simp⟩
  rw [← eq]
  exact hk.image _ (continuous_const_mul a).continuousOn

private lemma almost_connected_open (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ CompactSpace (ConnectedComponents H) := by
  let N := Subgroup.connectedComponentOfOne G
  letI : N.Normal := by
    constructor
    intro x hx g
    have cont : Continuous (fun y : G => g*y*g⁻¹) := by fun_prop
    have h := cont.mapsTo_connectedComponent (1:G) hx
    change g*x*g⁻¹ ∈ connectedComponent (1:G)
    simpa using h
  letI : IsClosed (N : Set G) := isClosed_connectedComponent
  let q := QuotientGroup.mk' N
  have ker : q.ker = N := QuotientGroup.ker_mk' N
  have hk : IsConnected (q.ker : Set G) := by
    rw [ker]
    exact isConnected_connectedComponent
  have quot : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  letI : TotallyDisconnectedSpace (G ⧸ N) := by
    apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
    have eq := quot.isQuotientMap.isCoinducing.image_connectedComponent (connected_fibers q quot.surjective hk) 1
    rw [map_one] at eq
    rw [← eq]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (QuotientGroup.eq_one_iff x).mpr hx
    · rintro rfl
      exact ⟨1,mem_connectedComponent,map_one q⟩
  obtain ⟨J,hJ,_⟩ := compact_open_subgroup (Set.univ : Set (G ⧸ N)) isOpen_univ (Set.mem_univ 1)
  let H := J.toSubgroup.comap q
  refine ⟨H,J.isOpen.preimage quot.continuous,?_⟩
  let r := q.subgroupComap J.toSubgroup
  have qr : IsOpenQuotientMap r := quot.restrictPreimage (J : Set (G ⧸ N))
  have hk' : IsConnected (r.ker : Set H) := by
    refine ⟨⟨1,r.ker.one_mem⟩,?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have eq : ((↑) : H → G) '' (r.ker : Set H) = (q.ker : Set G) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact congrArg Subtype.val (show r z = 1 from hz)
      · intro hx
        have he : q x = 1 := hx
        have hh : x ∈ H := by change q x ∈ J; rw [he]; exact J.one_mem
        exact ⟨⟨x,hh⟩,Subtype.ext he,rfl⟩
    exact eq.symm ▸ hk.isPreconnected
  let c : C(H,ConnectedComponents H) := ⟨ConnectedComponents.mk,ConnectedComponents.continuous_coe⟩
  have fact : Function.FactorsThrough c r := by
    intro a b hab
    apply ConnectedComponents.coe_eq_coe'.mpr
    have fiber := connected_fibers r qr.surjective hk' (r b)
    exact fiber.subset_connectedComponent (show b ∈ r ⁻¹' {r b} from rfl) hab
  let projection : C(H,J.toSubgroup) := ⟨r,qr.continuous⟩
  have projectionQuot : IsQuotientMap projection := qr.isQuotientMap
  let lifted := projectionQuot.lift c fact
  letI : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hJ
  apply Function.Surjective.compactSpace lifted.continuous
  intro y
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe y
  exact ⟨r x,congrArg (fun f : C(H,ConnectedComponents H) => f x) (projectionQuot.lift_comp c fact)⟩

/-- Compact Lie approximation, the compact group case of Peter–Weyl. -/
def H1 : Prop := ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [T2Space L] (V : Set L), IsOpen V → 1 ∈ V →
  ∃ (K : Subgroup L) (_ : K.Normal), IsCompact (K : Set L) ∧
    (K : Set L) ⊆ V ∧ AdmitsLieGroupStructure (L ⧸ K)

/-- The noncompact almost connected case of Lie approximation. -/
def H2 : Prop := ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L], ¬ CompactSpace L → CompactSpace (ConnectedComponents L) →
  ¬ TotallyDisconnectedSpace L → ∀ V : Set L, IsOpen V → 1 ∈ V →
  ∃ (K : Subgroup L) (_ : K.Normal), IsCompact (K : Set L) ∧
    (K : Set L) ⊆ V ∧ AdmitsLieGroupStructure (L ⧸ K)

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1.H1 := by
  intro compactApprox noncompactApprox G _ _ _ _ _
  by_cases ht : TotallyDisconnectedSpace G
  · exact disconnected_case G
  obtain ⟨H,hop,hc⟩ := almost_connected_open G
  have hclosed := H.isClosed_of_isOpen hop
  letI : LocallyCompactSpace H := hclosed.locallyCompactSpace
  have nontrivial : ¬ TotallyDisconnectedSpace H := by
    intro disconnected
    apply ht
    apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
    have hcl : IsClopen (H : Set G) := ⟨hclosed,hop⟩
    have he := hcl.connectedComponentIn_eq H.one_mem
    rw [← he,connectedComponentIn_eq_image H.one_mem]
    simp [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp disconnected]
  refine ⟨H,hop,?_⟩
  intro V hv h1
  have localApprox : ∃ (K : Subgroup H) (_ : K.Normal), IsCompact (K : Set H) ∧
      (K : Set H) ⊆ ((↑) : H → G) ⁻¹' V ∧ AdmitsLieGroupStructure (H ⧸ K) := by
    by_cases compact : CompactSpace H
    · exact compactApprox H _ (hv.preimage continuous_subtype_val) h1
    · exact noncompactApprox H compact hc nontrivial _ (hv.preimage continuous_subtype_val) h1
  obtain ⟨K,hn,hk,hsub,hl⟩ := localApprox
  exact ⟨K,hn,hk,fun _ ⟨_,hx,eq⟩ => eq ▸ hsub hx,hl⟩

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1
