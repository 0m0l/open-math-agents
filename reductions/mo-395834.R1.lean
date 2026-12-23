import OMAStatements.S_mo_395834

/-!
# Attainment split through the compact closure of genuine end maps

For the uncut polygonal disk and one-facet convex vessel registered by
Vol Case (@volcase), from Nandakumar R's MathOverflow question 395834.
An arbitrary sequence of wrappings, with a fixed material point translated
to the origin, has a uniformly convergent subsequence of end maps.
The closed convex hull of each anchored image is a translate of the
actual solid. Convex-hull volume converges: a fixed interior point is
eventually inside by Hahn--Banach separation, and the convex boundary
has Haar measure zero. Thus a maximizing sequence attains its volume
in this relaxation, with neither a bounded crease count nor a global
chord bound on concave material assumed.

This is not attainment in the original class. H1 is feasibility; H2
asks whether a positive relaxed body can be improved or represented by
a finite rigid shell of the same volume; H3 is dynamic recovery without
length loss. Flatness, coherent layer separation and the other arclength
inequality are proved rather than postulated for recovered whole motions.
No area-only universality or spherical optimizer is assumed.
-/
namespace OMA.R_mo_395834_R1
open OMA.S_mo_395834

namespace VesselMetric
open Set MeasureTheory
open scoped ENNReal NNReal
theorem timeVariation :
    eVariationOn (fun u:unitInterval => (u:ℝ)) univ = 1 := by
  have mono : Monotone (fun u:unitInterval => (u:ℝ)) := fun _ _ h => h
  have h:= (mono.monotoneOn (univ : Set unitInterval)).eVariationOn_eq
    (a:=0) (b:=1) (mem_univ _) (mem_univ _)
  have he : (univ : Set unitInterval) ∩ Icc 0 1 = univ :=
    Set.eq_univ_of_forall (fun u => ⟨mem_univ _,u.property⟩)
  rw [he] at h
  simpa using h

/-- At every time the original path-length axiom makes every convex piece of the blank
nonexpanding, regardless of how its final crease pattern varies. -/
theorem materialShort {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PseudoMetricSpace Y] {s : Set X} (hs : Convex ℝ s) (f:s→Y)
    (pres : ∀ γ:C(unitInterval,s),
      eVariationOn (fun t=>f (γ t)) univ=eVariationOn (fun t=>(γ t).val) univ) :
    LipschitzWith 1 f := by
  intro x y
  let L : ℝ → X := AffineMap.lineMap (x:X) (y:X)
  have lLip : LipschitzWith (nndist (x:X) (y:X)) L := lipschitzWith_lineMap _ _
  let γ : C(unitInterval,s) := ⟨fun u=> ⟨L u,hs.lineMap_mem x.property y.property u.property⟩,
    (lLip.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h0 : γ 0=x := by apply Subtype.ext;change AffineMap.lineMap (x:X) (y:X) 0=(x:X);simp
  have h1 : γ 1=y := by apply Subtype.ext;change AffineMap.lineMap (x:X) (y:X) 1=(y:X);simp
  have a:=eVariationOn.edist_le (fun t=>f (γ t)) (s:=univ) (x:=0) (y:=1) (mem_univ _) (mem_univ _)
  rw [h0,h1,pres γ] at a
  have b:=lLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ (fun u:unitInterval=>(u:ℝ)) univ)
  rw [timeVariation,mul_one] at b
  rw [ENNReal.coe_one,one_mul,Subtype.edist_eq,edist_nndist (x:X) (y:X)]
  exact a.trans b

end VesselMetric

namespace VesselCover
open Set Filter Topology
/-- Fixed, possibly concave blanks still give equicontinuity. In a sufficiently small neighborhood
of x each of the finitely many closed triangles through a neighboring y also contains x. -/
theorem piece_equicontinuous {X Y ι J:Type*} [MetricSpace X] [MetricSpace Y] [Finite ι]
    (B:ι→Set X) (closed:∀ i,IsClosed (B i)) (cover:∀ x,∃ i,x∈B i)
    (F:J→X→Y) (short:∀ j i,LipschitzOnWith 1 (F j) (B i)) : Equicontinuous F := by
  intro x
  apply Metric.equicontinuousAt_of_continuity_modulus (fun y=>dist x y) (by
    exact (continuous_const.dist continuous_id : Continuous (fun y:X=>dist x y)).tendsto' x 0 (dist_self x))
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, y∈B i → x∈B i := by
    rw [Filter.eventually_all]
    intro i;by_cases hx:x∈B i
    · exact Filter.Eventually.of_forall (fun _ _=>hx)
    · filter_upwards [(closed i).isOpen_compl.mem_nhds hx] with y hy
      exact fun z=>(hy z).elim
  filter_upwards [hs] with y hy
  intro j;obtain ⟨i,hi⟩:=cover y
  simpa using (short j i).dist_le_mul x (hy i hi) y hi
end VesselCover

namespace VesselCover
open Set Filter Topology
/-- Connectedness propagates a single bounded anchor; compactness upgrades the pointwise
bound to one uniform bound. This uses equicontinuity, not a global chord inequality. -/
theorem anchored_bound {X Y J:Type*} [TopologicalSpace X] [PreconnectedSpace X] [CompactSpace X]
    [MetricSpace Y] (F:J→X→Y) (p:Y) (a:X) (equi:Equicontinuous F)
    (anchor:∃ M:ℝ,∀ j,dist (F j a) p≤M) :
    ∃ M:ℝ,∀ x j,dist (F j x) p≤M := by
  let B:Set X:={x|∃ M:ℝ,∀ j,dist (F j x) p≤M}
  have close(x:X):∀ᶠ y in 𝓝 x,∀ j,dist (F j x) (F j y)<1 :=
    (Metric.equicontinuousAt_iff_right.mp (equi x)) 1 zero_lt_one
  have move(x y:X) (h:∀ j,dist (F j x) (F j y)<1) (hx:x∈B): y∈B := by
    obtain ⟨M,hM⟩:=hx
    refine ⟨1+M,fun j=>?_⟩
    calc
      _ ≤ dist (F j y) (F j x)+dist (F j x) p:=dist_triangle _ _ _
      _ ≤ _ := add_le_add (by simpa [dist_comm] using (h j).le) (hM j)
  have hc:IsClopen B := by
    constructor
    · apply isOpen_compl_iff.mp;apply isOpen_iff_mem_nhds.mpr;intro x hx
      filter_upwards [close x] with y hy
      exact fun h=>(hx : x∉B) (move y x (fun j=>by simpa [dist_comm] using hy j) h)
    · apply isOpen_iff_mem_nhds.mpr;intro x hx
      filter_upwards [close x] with y hy;exact move x y hy hx
  have all:B=univ:=hc.eq_univ ⟨a,anchor⟩
  let good:=fun S:Set X=>∃ M:ℝ,∀ x∈S,∀ j,dist (F j x) p≤M
  have hu:good univ:=isCompact_univ.induction_on (p:=good)
    ⟨0,fun _ h=>h.elim⟩
    (by rintro s t sub ⟨M,h⟩;exact ⟨M,fun x hx=>h x (sub hx)⟩)
    (by rintro s t ⟨A,hA⟩ ⟨D,hD⟩;refine ⟨max A D,?_⟩
        rintro x (hx|hx) j;exact (hA x hx j).trans (le_max_left _ _);exact (hD x hx j).trans (le_max_right _ _))
    (by
      intro x _;let U: Set X:={y|∀ j,dist (F j x) (F j y)<1}
      obtain ⟨M,hM⟩:x∈B:=by rw [all];exact mem_univ _
      have hU : U∈𝓝 x := close x
      refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,1+M,?_⟩
      intro y hy j
      exact (dist_triangle (F j y) (F j x) p).trans
        (add_le_add (by simpa [dist_comm] using (hy j).le) (hM j)))
  obtain ⟨M,h⟩:=hu
  exact ⟨M,fun x j=>h x (mem_univ _) j⟩
end VesselCover

section
open Set Filter Topology
open scoped BoundedContinuousFunction
theorem fixed_piece {P:Blank} (w:Wrapping P) (t:Time) {C:Set Plane}
    (conv:Convex ℝ C) (sub:C⊆P.region) :
    LipschitzWith 1 (fun x:C=>w.motion (t,⟨x.val,sub x.property⟩)) := by
  apply VesselMetric.materialShort conv
  intro γ
  let lift:C(C,P.region):=⟨fun x=>⟨x.val,sub x.property⟩,continuous_subtype_val.subtype_mk _⟩
  exact w.inextensible t (lift.comp γ)

theorem fixed_cover {P:Blank} :
    ∃ (n:ℕ) (B:Fin n→Set P.region), (∀ i,IsClosed (B i)) ∧ (∀ x,∃ i,x∈B i) ∧
      ∀ (w:Wrapping P) (t:Time) i,LipschitzOnWith 1 (fun p:P.region=>w.motion (t,p)) (B i) := by
  obtain ⟨n,v,region⟩:=P.polygonal
  let C:=fun i=>triangle (v i)
  let B:=fun i:Fin n=>(Subtype.val : P.region→Plane) ⁻¹' C i
  have sub(i):C i⊆P.region:=by rw [region];exact Set.subset_iUnion (fun j=>triangle (v j)) i
  refine ⟨n,B,fun i=>((Set.finite_range (v i)).isClosed_convexHull ℝ).preimage continuous_subtype_val,?_,?_⟩
  · intro x;have hx : x.val∈⋃ i,triangle (v i) := region.subset x.property;obtain ⟨i,hi⟩:=Set.mem_iUnion.1 hx;exact ⟨i,hi⟩
  · intro w t i x hx y hy
    exact fixed_piece w t (convex_convexHull ℝ _) (sub i) ⟨x.val,hx⟩ ⟨y.val,hy⟩

/-- Translated end maps for every one fixed material blank have a genuinely uniform subsequential limit,
even if the blank is concave and crease counts or intermediate motions are uncontrolled. -/
theorem anchored_end_limit (P:Blank) (a:P.region) (w:ℕ→Wrapping P) :
    ∃ g:P.region→Space, Continuous g ∧ ∃ φ:ℕ→ℕ, StrictMono φ ∧
       TendstoUniformly (fun n (x:P.region)=>(w (φ n)).motion (1,x)-(w (φ n)).motion (1,a)) g atTop := by
  classical
  obtain ⟨h⟩:=P.disk
  letI : CompactSpace P.region:=h.symm.compactSpace
  letI : PreconnectedSpace P.region:=h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous
  let F:=fun n (x:P.region)=>(w n).motion (1,x)-(w n).motion (1,a)
  have hc(n):Continuous (F n):=by
    change Continuous (fun x:P.region=>(w n).motion (1,x)-(w n).motion (1,a))
    exact ((w n).motion.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  obtain ⟨k,B,hB,cov,short⟩:=fixed_cover (P:=P)
  have eqF:Equicontinuous F:=by
    apply VesselCover.piece_equicontinuous B hB cov
    intro n i;apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [F,dist_sub_right] using (short (w n) 1 i).dist_le_mul x hx y hy
  obtain ⟨M,hm⟩:=VesselCover.anchored_bound F 0 a eqF ⟨0,fun j=>by simp [F]⟩
  let G:ℕ→(P.region→ᵇSpace):=fun n=>BoundedContinuousFunction.mkOfCompact ⟨F n,hc n⟩
  let A:=Set.range G
  let idx:A→ℕ:=fun q=>Classical.choose q.property
  have ix(q:A):G (idx q)=q.val:=Classical.choose_spec q.property
  have ce:Equicontinuous ((↑):A→P.region→Space):=by
    have eq: ((↑):A→P.region→Space) = (F ∘ idx) := by
      funext q x;change q.val x=G (idx q) x;rw [ix]
    rw [eq];exact eqF.comp idx
  have hk:=BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 M) (isCompact_closedBall _ _) A (by
    rintro g x ⟨n,rfl⟩;exact hm x n) ce
  obtain ⟨g,_,φ,hφ,hlim⟩:=hk.tendsto_subseq fun n=>subset_closure (Set.mem_range_self n)
  exact ⟨g,g.continuous,φ,hφ,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩
end

namespace VesselHull
open Set Filter Topology
/-- Removing the relative interior of a nonsingleton facet never removes an extreme point.
This remains true for any nonsingleton subset; no supporting-plane hypothesis is needed. -/
theorem relative_not_extreme {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B:Set E} (sub:B⊆A) (two:B.Nontrivial) :
    Disjoint (intrinsicInterior ℝ B) (A.extremePoints ℝ) := by
  refine Set.disjoint_left.mpr ?_
  intro x xi ext
  obtain ⟨q,hq,ne⟩:=two.exists_ne x
  obtain ⟨z,hz,eq⟩:=mem_intrinsicInterior.mp xi
  let dir:=q-x
  have xs:x ∈ affineSpan ℝ B:=subset_affineSpan _ _ (intrinsicInterior_subset xi)
  have vector:dir∈(affineSpan ℝ B).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hq) xs
  let g:ℝ→affineSpan ℝ B:=fun t=>⟨t • dir + x,
      AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ B).direction.smul_mem t vector) xs⟩
  have g0:g 0=z:=by apply Subtype.ext;simpa [g] using eq.symm
  have ct:Continuous g:=(continuous_id.smul continuous_const |>.add continuous_const).subtype_mk _
  have nz:∀ᶠ u:affineSpan ℝ B in 𝓝 z,(u:E)∈B := mem_interior_iff_mem_nhds.mp hz
  have near:∀ᶠ t:ℝ in 𝓝 0,(g t:E)∈B:=(ct.tendsto' 0 z g0).eventually nz
  have negnear:∀ᶠ t:ℝ in 𝓝 0,(g (-t):E)∈B:=
    (continuous_neg.tendsto' 0 0 (neg_zero)).eventually near
  have pos:∀ᶠ t:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hn,hp⟩:∃ t:ℝ,(g t:E)∈B ∧ (g (-t):E)∈B ∧ 0<t:=
    ((near.filter_mono nhdsWithin_le_nhds).and
      ((negnear.filter_mono nhdsWithin_le_nhds).and pos)).exists
  have l:x-t • dir∈A:=sub (by simpa [g,neg_smul,sub_eq_add_neg,add_comm] using hn)
  have r:x+t • dir∈A:=sub (by simpa [g,add_comm] using ht)
  have no:x-t • dir=x:=ext.2 l r (mem_openSegment_sub_add x (t • dir))
  exact smul_ne_zero hp.ne' (sub_ne_zero.mpr ne) (by simpa using no)
theorem closed_hull_remainder {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {A B:Set E} (compact:IsCompact A) (conv:Convex ℝ A) (sub:B⊆A) (two:B.Nontrivial) :
    closure (convexHull ℝ (frontier A \ intrinsicInterior ℝ B)) = A := by
  have incl:A.extremePoints ℝ ⊆ frontier A \ intrinsicInterior ℝ B := by
    intro x hx
    refine ⟨?_,fun h=>(Set.disjoint_left.mp (relative_not_extreme sub two)) h hx⟩
    rw [frontier,compact.isClosed.closure_eq]
    exact ⟨extremePoints_subset hx,fun h=>(Set.disjoint_left.mp (disjoint_interior_extremePoints A)) h hx⟩
  refine subset_antisymm (closure_minimal (convexHull_min ?_ conv) compact.isClosed) ?_
  · intro x hx; exact compact.isClosed.closure_eq ▸ frontier_subset_closure hx.1
  · exact (closure_convexHull_extremePoints compact conv).symm.subset.trans (closure_mono (convexHull_mono incl))
end VesselHull

section
open Set Filter Topology MeasureTheory
theorem flat_injective : Function.Injective flat := by
  intro x y e
  have e0:=congrArg (fun z:Space=>z 0) e
  have e1:=congrArg (fun z:Space=>z 1) e
  ext i;fin_cases i
  · simpa [flat] using e0
  · simpa [flat] using e1
theorem lid_nontrivial (K:Vessel) : K.lid.Nontrivial := by
  obtain ⟨x,hx⟩:=K.lidHasArea
  have nh : (flat ⁻¹' solid K.vertices)∈𝓝 x:=mem_interior_iff_mem_nhds.mp hx
  have h0 : ∀ᶠ y in 𝓝[≠] x,y∈flat ⁻¹' solid K.vertices := mem_nhdsWithin_of_mem_nhds nh
  have here:x∈flat ⁻¹' solid K.vertices:=interior_subset hx
  have h : ∀ᶠ y in 𝓝[≠] x,y∈flat ⁻¹' solid K.vertices ∧ y≠x :=
    h0.and self_mem_nhdsWithin
  obtain ⟨y,hy,ne⟩:=h.exists
  exact ⟨flat y,⟨hy,by simp [flat]⟩,flat x,⟨here,by simp [flat]⟩,fun e=>ne (flat_injective e)⟩
theorem hull_shell (K:Vessel):closure (convexHull ℝ K.shell)=solid K.vertices :=
  VesselHull.closed_hull_remainder (K.vertices.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) inter_subset_left (lid_nontrivial K)
theorem volume_anchored {P:Blank} (w:Wrapping P) (a:P.region) :
    volume (closure (convexHull ℝ (range (fun x:P.region=>w.motion (1,x)-w.motion (1,a)))))=w.vessel.capacity := by
  let c:=w.motion (1,a)
  let T:=AffineIsometryEquiv.constVAdd ℝ Space (-c)
  have he:range (fun x:P.region=>w.motion (1,x)-w.motion (1,a))=T '' w.vessel.shell:=by
    rw [←w.coversExactly,←Set.range_comp];congr 1;funext x
    change w.motion (1,x)-c=(-c)+w.motion (1,x);abel
  have hh:T '' convexHull ℝ w.vessel.shell = convexHull ℝ (T '' w.vessel.shell) := T.toAffineEquiv.toAffineMap.image_convexHull _
  rw [he,←hh]
  change volume (closure (T.toHomeomorph '' convexHull ℝ w.vessel.shell))=_
  rw [←T.toHomeomorph.image_closure,hull_shell]
  have h:T.toHomeomorph '' solid w.vessel.vertices=(fun z:Space=>c+z) ⁻¹' solid w.vessel.vertices:=by
    ext z;constructor
    · rintro ⟨x,hx,rfl⟩;change c+((-c)+x)∈solid w.vessel.vertices;simpa using hx
    · intro hz;refine ⟨c+z,hz,?_⟩;change (-c)+(c+z)=z;abel
  rw [h,MeasureTheory.measure_preimage_add]
  rfl
end

namespace VesselLimits
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
/-- Uniformly approximating a material image approximates its whole closed convex hull from outside.
The measuring argument needs no continuity of combinatorics or surface area. -/
theorem hull_upper {X E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:ℕ→X→E} {g:X→E} (lim:TendstoUniformly F g atTop) {K:Set E}
    (conv:Convex ℝ K) (inside:Set.range g⊆K) (r:ℝ) (hr:0<r) :
    ∀ᶠ n in atTop, closure (convexHull ℝ (Set.range (F n)))⊆cthickening r K := by
  filter_upwards [Metric.tendstoUniformly_iff.mp lim r hr] with n hn
  apply closure_minimal _ isClosed_cthickening
  apply convexHull_min _ (conv.cthickening r)
  rintro z ⟨x,rfl⟩
  exact mem_cthickening_of_dist_le _ (g x) _ _ (inside (mem_range_self x)) (by simpa [dist_comm] using (hn x).le)

theorem volume_upper {X E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ:Measure E) [IsFiniteMeasureOnCompacts μ]
    {F:ℕ→X→E} {g:X→E} (lim:TendstoUniformly F g atTop) {K:Set E} (comp:IsCompact K)
    (conv:Convex ℝ K) (inside:Set.range g⊆K) {v:ℝ≥0∞}
    (hvol:Tendsto (fun n=>μ (closure (convexHull ℝ (Set.range (F n))))) atTop (𝓝 v)) :
    v≤μ K := by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=μ) (s:=K)
      ⟨1,zero_lt_one,comp.cthickening.measure_ne_top⟩ comp.isClosed
  apply le_of_tendsto_of_tendsto (b:=𝓝[>] (0:ℝ)) tendsto_const_nhds (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (α:=ℝ)] with r hr
  apply le_of_tendsto hvol
  filter_upwards [hull_upper lim conv inside r hr] with n h
  exact measure_mono h
end VesselLimits

section
open Filter Set Topology MeasureTheory
open scoped ENNReal
/-- Every blank admitting any vessel has a compact convex relaxed limit whose measured
volume is at least the genuine supremum. The limit need not itself be a Wrapping. -/
theorem relaxed_witness (P:Blank) (a:P.region) (seed:Wrapping P) :
    ∃ (g:P.region→Space)(w:ℕ→Wrapping P), Continuous g ∧
      TendstoUniformly (fun n (x:P.region)=>(w n).motion (1,x)-(w n).motion (1,a)) g atTop ∧
      Tendsto (fun n=>(w n).vessel.capacity) atTop (𝓝 (capacitySupremum P)) ∧
      IsCompact (closure (convexHull ℝ (range g))) ∧
      capacitySupremum P ≤ volume (closure (convexHull ℝ (range g))) := by
  classical
  obtain ⟨h⟩:=P.disk
  letI : CompactSpace P.region:=h.symm.compactSpace
  obtain ⟨v,_,vl,mem⟩:=exists_seq_tendsto_sSup
      (show (attainable P).Nonempty from ⟨_,mem_range_self seed⟩) (OrderTop.bddAbove _)
  let w:=fun n=>Classical.choose (mem n)
  have hw(n):(w n).vessel.capacity=v n:=Classical.choose_spec (mem n)
  obtain ⟨g,gc,φ,mon,fg⟩:=anchored_end_limit P a w
  have vl2:Tendsto (fun n=>(w (φ n)).vessel.capacity) atTop (𝓝 (capacitySupremum P)):=by
    simpa only [hw,Function.comp_def,capacitySupremum] using vl.comp mon.tendsto_atTop
  let K:=closure (convexHull ℝ (range g))
  have cv:Convex ℝ K:=(convex_convexHull ℝ _).closure
  have inside:range g⊆K:=(subset_convexHull ℝ _).trans subset_closure
  obtain ⟨R,sub⟩:=(isCompact_range gc).isBounded.subset_closedBall (0:Space)
  have ck:IsCompact K:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal (convexHull_min sub (convex_closedBall _ _)) Metric.isClosed_closedBall)
  refine ⟨g,fun n=>w (φ n),gc,fg,vl2,ck,VesselLimits.volume_upper volume fg ck cv inside ?_⟩
  simpa only [volume_anchored] using vl2
end

namespace VesselLimits
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
/-- Uniformly perturbing an image cannot lose any fixed interior point of its convex hull.
A separating functional witnesses a miss; the inscribed ball contradicts its operator norm. -/
theorem inside_eventually {X E:Type*} [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:ℕ→X→E} {g:X→E} (lim:TendstoUniformly F g atTop) {x:E}
    (xi:x∈interior (closure (convexHull ℝ (range g)))) :
    ∀ᶠ n in atTop,x∈closure (convexHull ℝ (range (F n))) := by
  obtain ⟨R,Rp,ballsub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp xi)
  filter_upwards [Metric.tendstoUniformly_iff.mp lim (R/3) (by positivity)] with n near
  by_contra miss
  let A:=closure (convexHull ℝ (range (F n)))
  obtain ⟨f,t,sep,tx⟩:=geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _).closure isClosed_closure miss
  have fdist(u:X):f (F n u)<t:=sep _ (subset_closure (subset_convexHull ℝ _ (mem_range_self u)))
  have fp:0<‖f‖:=by
    apply norm_pos_iff.mpr;intro e
    have :=(fdist (Classical.ofNonempty:X)).trans tx
    simp [e] at this
  let H:Set E:={y|f y≤f x+(R/3)*‖f‖}
  have sub:closure (convexHull ℝ (range g))⊆H:=by
    apply closure_minimal _ (isClosed_le f.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro y ⟨u,rfl⟩
    have L:=f.le_opNorm (g u-F n u)
    rw [map_sub,Real.norm_eq_abs] at L
    have d:‖g u-F n u‖≤R/3:=by simpa [←dist_eq_norm,dist_comm] using (near u).le
    change f (g u)≤_
    linarith [le_abs_self (f (g u)-f (F n u)),mul_le_mul_of_nonneg_left d fp.le,fdist u]
  obtain ⟨u,nu,fu⟩:=f.exists_lt_apply_of_lt_opNorm (show ‖f‖/2<‖f‖ by linarith)
  have tdir:∃ v:E,‖v‖<1 ∧ ‖f‖/2<f v := by
    rw [Real.norm_eq_abs] at fu
    rcases le_total 0 (f u) with p|p
    · exact ⟨u,nu,by simpa [abs_of_nonneg p] using fu⟩
    · exact ⟨-u,by simpa using nu,by simpa [abs_of_nonpos p] using fu⟩
  obtain ⟨v,nv,fv⟩:=tdir
  have bin:x+R • v∈ball x R:=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Rp.le]
    simpa using mul_lt_mul_of_pos_left nv Rp
  have endp:=sub (ballsub bin)
  change f (x+R • v)≤f x+(R/3)*‖f‖ at endp
  rw [map_add,map_smul,smul_eq_mul] at endp
  nlinarith [mul_lt_mul_of_pos_left fv Rp,mul_pos Rp fp]
/-- The converse measure inequality follows without counting facets or selecting uniform crease graphs. -/
theorem volume_lower {X E:Type*} [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ:Measure E) [μ.IsAddHaarMeasure]
    {F:ℕ→X→E} {g:X→E} (lim:TendstoUniformly F g atTop) {v:ℝ≥0∞}
    (hvol:Tendsto (fun n=>μ (closure (convexHull ℝ (range (F n))))) atTop (𝓝 v)):
    μ (closure (convexHull ℝ (range g)))≤v := by
  let K:=closure (convexHull ℝ (range g))
  let C:=fun n=>closure (convexHull ℝ (range (F n)))
  let B:=fun k:ℕ=>⋂ n≥k,C n
  have sb:interior K⊆⋃ k,B k:=by
    intro x h;obtain ⟨k,hk⟩:=eventually_atTop.1 (inside_eventually lim h)
    exact mem_iUnion.mpr ⟨k,mem_iInter₂.mpr hk⟩
  have mb:Monotone B:=fun _ _ h _ hx=>mem_iInter₂.mpr (fun n hn=>mem_iInter₂.mp hx n (h.trans hn))
  have mu:μ (interior K)≤v:=by
    apply (measure_mono sb).trans
    rw [mb.measure_iUnion];apply iSup_le;intro k
    apply ge_of_tendsto hvol
    filter_upwards [eventually_ge_atTop k] with n hn
    exact measure_mono (iInter₂_subset n hn)
  have zero:μ (frontier K)=0:=(convex_convexHull ℝ _).closure.addHaar_frontier μ
  have inc:K⊆interior K∪frontier K:=by
    intro x hx;by_cases hi:x∈interior K
    · exact Or.inl hi
    · exact Or.inr ⟨subset_closure hx,hi⟩
  exact (measure_mono inc).trans ((measure_union_le _ _).trans (by simpa [zero] using mu))
end VesselLimits

section
open Filter Set Topology MeasureTheory
open scoped ENNReal
/-- No normalized reachable limit has a convex-hull volume greater than the true supremum. -/
theorem relaxed_le {P:Blank} (a:P.region) (w:ℕ→Wrapping P) {g:P.region→Space}
   (lim:TendstoUniformly (fun n (x:P.region)=>(w n).motion (1,x)-(w n).motion (1,a)) g atTop) :
   volume (closure (convexHull ℝ (range g)))≤capacitySupremum P := by
 letI : Nonempty P.region:=⟨a⟩
 obtain ⟨v,_,φ,hm,hv⟩:=isCompact_univ.tendsto_subseq
    (fun n=>mem_univ ((w n).vessel.capacity))
 have lg:TendstoUniformly (fun n (x:P.region)=>(w (φ n)).motion (1,x)-(w (φ n)).motion (1,a)) g atTop :=
    fun U hU=>hm.tendsto_atTop.eventually (lim U hU)
 apply (VesselLimits.volume_lower volume lg (v:=v) (by simpa only [volume_anchored,Function.comp_def] using hv)).trans
 exact le_of_tendsto hv (Eventually.of_forall (fun n=>le_sSup (show (w (φ n)).vessel.capacity∈attainable P from mem_range_self _)))
/-- The noncrossing condition is closed under uniform convergence of entire admissible motions;
it needs a single joint separation, not a fresh arbitrary choice for each time. -/
theorem motion_closed {P:Blank} (q:ℕ→Wrapping P) (M:C(Time × P.region,Space))
    (lim:TendstoUniformly (fun n (tp:Time×P.region)=>(q n).motion tp) M atTop) :
    (∀ p:P.region,M (0,p)=flat p.val) ∧ AllowsLayerContact P M ∧
    ∀ t (γ:C(Time,P.region)),eVariationOn (fun s=>M (t,γ s)) univ ≤ eVariationOn (fun s=>(γ s).val) univ := by
 refine ⟨?_,?_,?_⟩
 · intro p;apply tendsto_nhds_unique (lim.tendsto_at (0,p))
   simpa only [Wrapping.startsFlat] using (tendsto_const_nhds (f:=atTop) (x:=flat p.val))
 · intro ε hε
   obtain ⟨n,hn⟩:=(Metric.tendstoUniformly_iff.mp lim (ε/2) (by positivity)).exists
   obtain ⟨G,start,inj,close⟩:=(q n).noncrossing (ε/2) (by positivity)
   refine ⟨G,start,inj,fun tp=>?_⟩
   have h:=dist_triangle (G tp) ((q n).motion tp) (M tp)
   linarith [close tp,show dist ((q n).motion tp) (M tp)<ε/2 by simpa [dist_comm] using hn tp]
 · intro t γ
   refine iSup_le fun ⟨m,⟨u,hu,_⟩⟩=>?_
   have ht:Tendsto (fun n=>∑ i∈Finset.range m,edist ((q n).motion (t,γ (u (i+1)))) ((q n).motion (t,γ (u i)))) atTop
      (𝓝 (∑ i∈Finset.range m,edist (M (t,γ (u (i+1)))) (M (t,γ (u i))))) :=
     tendsto_finsetSum _ (fun i _=>(lim.tendsto_at _).edist (lim.tendsto_at _))
   apply le_of_tendsto ht (Eventually.of_forall (fun n=>?_))
   exact (eVariationOn.sum_le (f:=fun s=>(q n).motion (t,γ s)) (n:=m) hu (fun _=>mem_univ _)).trans_eq ((q n).inextensible t γ)
end

section
open OMA.S_mo_395834 Set Filter Topology MeasureTheory
open scoped ENNReal
/-- Pure feasibility: produce any vessel. No statement about optimality. -/
def H1 : Prop := ∀ P:Blank, Nonempty (Wrapping P)
/-- Geometric regularization or improvement of a positive relaxed end body. The regular
representative may differ from the limiting placement; only its capacity must agree.
Neither alternatives' end map need come with an admissible motion to it. -/
def H2 : Prop :=
  ∀ (P:Blank) (a:P.region) (w:ℕ→Wrapping P) (g:P.region→Space),
  Continuous g →
  TendstoUniformly (fun n (x:P.region)=>(w n).motion (1,x)-(w n).motion (1,a)) g atTop →
  let K:=closure (convexHull ℝ (range g))
  IsCompact K → 0<volume K →
  (∃ (V:Vessel) (f:C(P.region,Space)),HasCreasePattern P f ∧ range f=V.shell ∧
     V.capacity=volume K ∧ ∃ q:ℕ→Wrapping P,
       TendstoUniformly (fun n (x:P.region)=>(q n).motion (1,x)-(q n).motion (1,a))
         (fun x=>f x-f a) atTop) ∨
  (∃ (q:ℕ→Wrapping P) (h:P.region→Space),
     TendstoUniformly (fun n (x:P.region)=>(q n).motion (1,x)-(q n).motion (1,a)) h atTop ∧
     volume K < volume (closure (convexHull ℝ (range h))))
/-- Dynamic recovery of regular endpoints: lift terminal convergence to a whole motion
without losing any test path's length. Initial flatness, coherent layer separation, and
the opposite arclength inequality follow from the limit, rather than being assumed. -/
def H3 : Prop :=
  ∀ (P:Blank) (a:P.region) (V:Vessel) (f:C(P.region,Space)),
  HasCreasePattern P f → range f=V.shell →
  (∃ q:ℕ→Wrapping P,TendstoUniformly (fun n (x:P.region)=>(q n).motion (1,x)-(q n).motion (1,a))
     (fun x=>f x-f a) atTop) →
  ∃ (q:ℕ→Wrapping P) (M:C(Time×P.region,Space)),
   TendstoUniformly (fun n (tp:Time×P.region)=>(q n).motion tp) M atTop ∧
   (∀ x:P.region,M (1,x)=f x) ∧ ∀ t (γ:C(Time,P.region)),
     eVariationOn (fun s=>(γ s).val) univ ≤ eVariationOn (fun s=>M (t,γ s)) univ
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_395834.main := by
 intro h1 h2 h3 P
 obtain ⟨seed⟩:=h1 P
 obtain ⟨p,hp⟩:=P.hasInterior
 let a:P.region:=⟨p,interior_subset hp⟩
 obtain ⟨g,w,gc,lim,_,kc,sup_le⟩:=relaxed_witness P a seed
 have eq:volume (closure (convexHull ℝ (range g)))=capacitySupremum P:=(relaxed_le a w lim).antisymm sup_le
 have pos:0<seed.vessel.capacity:=MeasureTheory.Measure.measure_pos_of_nonempty_interior _ seed.vessel.hasInterior
 have le:seed.vessel.capacity≤capacitySupremum P:=le_sSup (show seed.vessel.capacity∈attainable P from mem_range_self _)
 rcases h2 P a w g gc lim kc (pos.trans_le (le.trans sup_le)) with ⟨V,f,crease,cover,cap,regular⟩|⟨q,h,hh,improves⟩
 · obtain ⟨q,M,whole,Mf,minlen⟩:=h3 P a V f crease cover regular
   obtain ⟨start,layer,maxlen⟩:=motion_closed q M whole
   have e:(fun x:P.region=>M (1,x))=f:=funext Mf
   let best:Wrapping P:=⟨V,M,start,fun t γ=>(maxlen t γ).antisymm (minlen t γ),layer,by rw [e];exact crease,by rw [e];exact cover⟩
   refine ⟨best,mem_range_self best,?_⟩
   intro c hc;change c≤V.capacity;rw [cap,eq]
   exact le_sSup hc
 · exact (improves.not_ge ((relaxed_le a q hh).trans eq.ge)).elim
end

end OMA.R_mo_395834_R1
