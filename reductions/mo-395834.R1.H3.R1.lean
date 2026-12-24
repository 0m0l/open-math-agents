import OMAReductions.R_mo_395834_R1

/-!
# From a planar packet and a marked ambient chart to a whole motion

For Nandakumar R's polygonal paper problem as registered by Vol Case.
The first statement concerns moving the original stock in its own plane,
independent of any vessel. The second is a static marked approximation
of a weakly approximable finite-crease vessel shell, independent of any material motion:
the approximating extension is prescribed on a small rigid patch.
Finite-crease arclength, actual endpoint approximation, and using ONE
coherent embedding throughout unfolding are proved below. The folding
construction is in the spirit of Demaine, Devadoss, Mitchell and
O'Rourke, Continuous Foldability of Polygonal Paper (CCCG 2004).
For the marked topological approximation compare Bing and Craggs.
-/
namespace OMA.R_mo_395834_R1_H3_R1
open OMA.S_mo_395834 Set Filter Topology
open scoped ENNReal

/-- Compress into a small material neighborhood by a planar, length-preserving
motion inside the given blank. At least one open set of possible packet
centers is required; no target or final shell enters this statement. -/
def H1 : Prop := ∀ P:Blank,∃ U:Set Plane,IsOpen U ∧ U.Nonempty ∧ U⊆interior P.region ∧
  ∀ c:P.region,c.val∈U → ∀r:ℝ,0<r →
    ∃ (m:C(Time×P.region,P.region)) (F:C(Time×P.region,Space)),
      (∀p:P.region,m (0,p)=p) ∧ (∀z,F z=flat (m z).val) ∧
      (∀t (γ:C(Time,P.region)),eVariationOn (fun s=>(m (t,γ s)).val) univ
        =eVariationOn (fun s=>(γ s).val) univ) ∧
      (∀t,PreservesMaterialLengths P (fun p=>F (t,p))) ∧
      AllowsLayerContact P F ∧ (∀p:P.region,dist (m (1,p)).val c.val<r)

/-- Static marked thickening, only for a finite-crease map onto an actual
convex vessel shell, not for arbitrary continuous wild maps. The chart center
is strictly inside the material. No time evolution of paper is presumed.
Only its Euclidean placement frame moves by ambient isometries. -/
def H2 : Prop := ∀ (P:Blank) (V:Vessel) (f:C(P.region,Space)),
  HasCreasePattern P f → Set.range f=V.shell → ∀ (c:P.region) (A:Plane→ᵃⁱ[ℝ]Space)
  (r:ℝ),0<r → Metric.ball c.val r⊆interior P.region →
  (∀p:P.region,dist p.val c.val<r → f p=A p.val) →
  (∀e:ℝ,0<e → ∃G:C(P.region,Space),Function.Injective G ∧ ∀p,dist (G p) (f p)<e) →
  ∃ K:C(Time×Space,Space),(∀t:Time,Isometry (fun z=>K (t,z))) ∧
    (∀z:Space,K (0,z)=z) ∧ (∀x:Plane,K (1,flat x)=A x) ∧
    ∀e:ℝ,0<e → ∃D:C(Space,Space),UniformContinuous D ∧
      (∃ h:ℝ,0<h ∧ InjOn D {y:Space|∃p:P.region,dist y (flat p.val)<h} ∧
        ∀p:P.region,dist p.val c.val<r/2 → ∀y:Space,dist y (flat p.val)<h → D y=K (1,y)) ∧
      ∀p:P.region,dist (D (flat p.val)) (f p)<e

section
namespace VesselVariation
open Set Filter Topology
/-- In a finite closed time cover one may transmit a property forward between any two times
in the same piece, even though no finite partition into intervals avoiding creases need exist. -/
theorem last_visit {ι:Type*} [Finite ι] (B:ι→Set unitInterval) (closed:∀ i,IsClosed (B i))
    (cover:∀ x,∃ i,x∈B i) {a b:unitInterval} (ab:a≤b) (P:unitInterval→Prop) (pa:P a)
    (jump:∀ i x y, a≤x → x≤y → y≤b → x∈B i → y∈B i → P x → P y) : P b := by
 classical
 let D:=fun i=>Icc a b ∩ B i
 have md(i):IsCompact (D i):=isCompact_Icc.inter_right (closed i)
 let L:=fun i=>if h:(D i).Nonempty then ((md i).exists_isGreatest h).choose else a
 have leg(i)(h:(D i).Nonempty):IsGreatest (D i) (L i):=by
   simpa [L,h] using ((md i).exists_isGreatest h).choose_spec
 let S: Set unitInterval := insert a (range L) ∩ {t | a≤t ∧ t≤b ∧ P t}
 have sf:S.Finite:=((Set.finite_range L).insert a).inter_of_left _
 have sa:a∈S:=⟨mem_insert a _,le_rfl,ab,pa⟩
 obtain ⟨m,hm⟩:=sf.isCompact.exists_isGreatest ⟨a,sa⟩
 obtain ⟨_,am,mb,pm⟩:=hm.1
 rcases mb.eq_or_lt with rfl|mb
 · exact pm
 · exfalso
   let U:Set unitInterval:={y | ∀ i, y∈B i → m∈B i}
   have hu : U∈𝓝 m := by
     change ∀ᶠ y in 𝓝 m, ∀ i, y∈B i → m∈B i
     rw [Filter.eventually_all]
     intro i;by_cases h:m∈B i
     · exact Filter.Eventually.of_forall (fun _ _=>h)
     · filter_upwards [(closed i).isOpen_compl.mem_nhds h] with z hz
       exact fun q=>(hz q).elim
   have hmcl:m∈closure (Ioc m b):=by rw [closure_Ioc mb.ne]; exact ⟨le_rfl,mb.le⟩
   obtain ⟨y,hy,my,yb⟩:=(mem_closure_iff_nhds.mp hmcl) U hu
   obtain ⟨i,hi⟩:=cover y
   have yd:y∈D i:=⟨⟨am.trans my.le,yb⟩,hi⟩
   have lg:=leg i ⟨y,yd⟩
   have ml:m<L i:=my.trans_le (lg.2 yd)
   have pl:=jump i m (L i) am ml.le lg.1.1.2 (hy i hi) lg.1.2 pm
   exact ml.not_ge (hm.2 ⟨Or.inr (mem_range_self i),lg.1.1.1,lg.1.1.2,pl⟩)
end VesselVariation
end

section
namespace VesselVariation
open Set
open scoped ENNReal
theorem curve_comparison {X Y ι:Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [Finite ι]
    (B:ι→Set unitInterval) (closed:∀ i,IsClosed (B i)) (cover:∀ x,∃ i,x∈B i)
    (f:unitInterval→X) (g:unitInterval→Y)
    (short:∀ i,∀ x ∈ B i,∀ y ∈ B i,edist (f x) (f y)≤edist (g x) (g y)) :
    eVariationOn f univ ≤ eVariationOn g univ := by
 have one {a b:unitInterval} (ab:a≤b) : edist (f a) (f b) ≤ eVariationOn g (Icc a b) := by
   apply last_visit B closed cover ab (fun x=>edist (f a) (f x) ≤ eVariationOn g (Icc a x)) (by simp)
   intro i x y ax xy _ hx hy h
   calc
    _ ≤ edist (f a) (f x) + edist (f x) (f y) := edist_triangle _ _ _
    _ ≤ eVariationOn g (Icc a x) + eVariationOn g (Icc x y) :=
      add_le_add h ((short i x hx y hy).trans (eVariationOn.edist_le g (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy)))
    _ = _ := by simpa using eVariationOn.Icc_add_Icc g ax xy (mem_univ x)
 refine iSup_le fun ⟨n,⟨u,hu,_⟩⟩=>?_
 calc
   ∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i)) ≤
       ∑ i ∈ Finset.range n, eVariationOn g (Icc (u i) (u (i+1))) := by
      apply Finset.sum_le_sum;intro i _
      rw [edist_comm];exact one (hu (Nat.le_succ i))
   _ = _ := eVariationOn.sum' g hu
   _ ≤ _ := eVariationOn.mono g (subset_univ _)
end VesselVariation
end
open Set Filter Topology OMA.S_mo_395834
theorem crease_lengths {P:Blank}{f:P.region→Space}(charts:HasCreasePattern P f):PreservesMaterialLengths P f:=by
 obtain ⟨n,v,region,fits⟩:=charts
 intro γ
 let B:=fun i:Fin n=>(fun t:Time=>(γ t).val) ⁻¹' triangle (v i)
 have cl(i):IsClosed (B i):=((Set.finite_range (v i)).isClosed_convexHull ℝ).preimage (continuous_subtype_val.comp γ.continuous)
 have cv(t):∃ i,t∈B i:=by have h: (γ t).val∈⋃ i,triangle (v i):=region.subset (γ t).property;obtain ⟨i,hi⟩:=mem_iUnion.mp h;exact ⟨i,hi⟩
 have iso(i)(x:Time)(hx:x∈B i)(y:Time)(hy:y∈B i):edist (f (γ x)) (f (γ y))=edist (γ x).val (γ y).val:=by
   obtain ⟨A,eq⟩:=fits i;rw [eq _ hx,eq _ hy,A.isometry.edist_eq]
 exact le_antisymm (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(iso i x hx y hy).le))
   (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(iso i x hx y hy).ge))

theorem patch_germ {P:Blank}(f:C(P.region,Space))(pat:HasCreasePattern P f)
 (U:Set Plane)(op:IsOpen U)(nu:U.Nonempty)(sub:U⊆P.region):
 ∃c:P.region,c.val∈U ∧ ∃A:Plane→ᵃⁱ[ℝ]Space,∃δ:ℝ,0<δ ∧ Metric.ball c.val δ⊆U ∧
   ∀p:P.region,dist p.val c.val<δ→f p=A p.val:=by
 obtain ⟨n,v,region,fit⟩:=pat
 let Q:Option (Fin n)→Set Plane
  | none=>Uᶜ
  | some i=>triangle (v i)
 have closed:∀i,IsClosed (Q i):=by
   intro i;cases i with
   | none=>exact op.isClosed_compl
   | some i=>exact (finite_range (v i)).isClosed_convexHull ℝ
 have cover:(⋃i,Q i)=univ:=by
   apply eq_univ_of_forall
   intro x;by_cases hx:x∈U
   · obtain ⟨i,hi⟩:=mem_iUnion.mp (region.subset (sub hx));exact mem_iUnion.mpr ⟨some i,hi⟩
   · exact mem_iUnion.mpr ⟨none,hx⟩
 obtain ⟨x,xt,xi⟩:=(dense_iUnion_interior_of_closed closed cover).exists_mem_open op nu
 obtain ⟨idx,hidx⟩:=mem_iUnion.mp xt
 cases idx with
 | none=>exact False.elim ((interior_subset hidx) xi)
 | some i=>
   obtain ⟨d,hd,bd⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hidx)
   obtain ⟨e,he,be⟩:=Metric.isOpen_iff.mp op x xi
   obtain ⟨A,eq⟩:=fit i
   exact ⟨⟨x,sub xi⟩,xi,A,min d e,lt_min hd he,(Metric.ball_subset_ball (min_le_right _ _)).trans be,
     fun p h=>eq p (bd (h.trans_le (min_le_left _ _)))⟩

section
variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X]
theorem weak_static (a : P) (f:C(P,X)) (W:ℕ → C(P,X))
 (close : ∀ δ:ℝ, 0<δ → ∃ n, ∀ x, dist (W n x-W n a) (f x-f a)<δ)
 (emb : ∀ n (δ:ℝ), 0<δ → ∃ E:C(P,X), Function.Injective E ∧
    ∀ x, dist (E x) (W n x)<δ) :
 ∀ δ:ℝ, 0<δ → ∃ E:C(P,X), Function.Injective E ∧ ∀ x, dist (E x) (f x)<δ := by
 intro δ pos
 obtain ⟨n,nr⟩:=close (δ/2) (half_pos pos)
 obtain ⟨E,inj,er⟩:=emb n (δ/2) (half_pos pos)
 let c := f a-W n a
 let G:C(P,X):=⟨fun x=>E x+c,E.continuous.add continuous_const⟩
 refine ⟨G,fun x y eq=>inj (add_right_cancel eq),?_⟩
 intro x
 have one : dist (E x+c) (W n x+c) <δ/2 := by rw [dist_add_right];exact er x
 have two : dist (W n x+c) (f x)<δ/2 := by
   have h:=nr x
   rw [dist_eq_norm] at h ⊢
   have same : W n x+c-f x=(W n x-W n a)-(f x-f a) := by dsimp [c];abel
   rwa [same]
 exact lt_of_le_of_lt (dist_triangle (G x) (W n x+c) (f x)) (by change dist (E x+c) (W n x+c)+_ <_;linarith)
end

theorem weak_of_true {P:Blank}(a:P.region)(f:C(P.region,Space))(q:ℕ→Wrapping P)
 (lim:TendstoUniformly (fun n (x:P.region)=>(q n).motion (1,x)-(q n).motion (1,a))
   (fun x=>f x-f a) atTop):
 ∀ δ:ℝ,0<δ→∃ E:C(P.region,Space),Function.Injective E ∧∀ x,dist (E x) (f x)<δ:=by
 let W:=fun n=>(q n).motion.comp ((ContinuousMap.const _ (1:Time)).prodMk (.id _))
 apply weak_static a f W
 · intro δ dp
   obtain ⟨n,hn⟩:=(Metric.tendstoUniformly_iff.mp lim δ dp).exists
   exact ⟨n,fun x=>(dist_comm _ _).trans_lt (hn x)⟩
 · intro n δ dp
   obtain ⟨G,_,inj,near⟩:=(q n).noncrossing δ dp
   exact ⟨G.comp ((ContinuousMap.const _ (1:Time)).prodMk (.id _)),inj 1,fun x=>near (1,x)⟩

/-- A common clock for joining both ideal histories and their embedded
approximants. The branch and time depend on the clock, not the histories. -/
theorem joint_clock (P:Blank) :
    ∃ J:C(Time×P.region,Space)→C(Time×P.region,Space)→C(Time×P.region,Space),
      (∀F G p,J F G (0,p)=F (0,p)) ∧
      (∀F G,(∀p:P.region,F (1,p)=G (0,p))→∀p,J F G (1,p)=G (1,p)) ∧
      ∀t:Time,(∃s:Time,∀F G,(∀p:P.region,F (1,p)=G (0,p))→∀p,J F G (t,p)=F (s,p)) ∨
                ∃s:Time,∀F G,(∀p:P.region,F (1,p)=G (0,p))→∀p,J F G (t,p)=G (s,p) := by
  let e (t:Time):Time:=⟨min 1 (2*t.val),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩
  let l (t:Time):Time:=⟨max 0 (2*t.val-1),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩
  have ec : Continuous e := by dsimp [e]; fun_prop
  have lc : Continuous l := by dsimp [l]; fun_prop
  let J (F G:C(Time×P.region,Space)) : C(Time×P.region,Space) :=
    ⟨fun z=>F (e z.1,z.2)+G (l z.1,z.2)-G (0,z.2),
      ((F.continuous.comp ((ec.comp continuous_fst).prodMk continuous_snd)).add
        (G.continuous.comp ((lc.comp continuous_fst).prodMk continuous_snd))).sub
        (G.continuous.comp (continuous_const.prodMk continuous_snd))⟩
  have e0 : e 0=0 := by apply Subtype.ext; norm_num [e]
  have l0 : l 0=0 := by apply Subtype.ext; norm_num [l]
  have e1 : e 1=1 := by apply Subtype.ext; norm_num [e]
  have l1 : l 1=1 := by apply Subtype.ext; norm_num [l]
  refine ⟨J,?_,?_,?_⟩
  · intro F G p; change F (e 0,p)+G (l 0,p)-G (0,p)=_; rw [e0,l0]; abel
  · intro F G seam p; change F (e 1,p)+G (l 1,p)-G (0,p)=_; rw [e1,l1,seam]; abel
  · intro t; by_cases h:2*t.val≤1
    · left; refine ⟨e t,?_⟩; intro F G _ p
      have z:l t=0:=by apply Subtype.ext; exact max_eq_left (by linarith)
      change _+G (l t,p)-G (0,p)=_; rw [z]; abel
    · right; refine ⟨l t,?_⟩; intro F G seam p
      have z:e t=1:=by apply Subtype.ext; exact min_eq_left (le_of_not_ge h)
      change F (e t,p)+_-_= _; rw [z,seam]; abel



theorem main : H1 → H2 → OMA.R_mo_395834_R1.H3 := by
  intro packet marked P a V f pat shell prior
  obtain ⟨old,ol⟩:=prior
  have weak:=weak_of_true a f old ol
  obtain ⟨U,op,nu,inc,pack⟩:=packet P
  obtain ⟨c,cu,A,r,rp,inside,germ⟩:=patch_germ f pat U op nu (inc.trans interior_subset)
  obtain ⟨m,F,m0,frm,mLen,fLen,layer,near⟩:=pack c cu (r/2) (half_pos rp)
  obtain ⟨K,rigid,k0,k1,align⟩:=marked P V f pat shell c A r rp (inside.trans inc) germ weak
  obtain ⟨J,j0,j1,jat⟩:=joint_clock P
  let rev : C(Time×P.region,Time×P.region) :=
    ⟨fun z=>(unitInterval.symm z.1,z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let turn (X:C(Time×P.region,Space)) : C(Time×P.region,Space) :=
    ⟨fun z=>K (z.1,X (1,z.2)),
      K.continuous.comp (continuous_fst.prodMk (X.continuous.comp (continuous_const.prodMk continuous_snd)))⟩
  let blend (X Z:C(Time×P.region,Space)) := J (J X (turn X)) Z
  let meets (X Z:C(Time×P.region,Space)) := ∀p:P.region,K (1,X (1,p))=Z (0,p)
  have link (X:C(Time×P.region,Space)) (p:P.region) : X (1,p)=turn X (0,p) := (k0 _).symm
  have twice (X Z:C(Time×P.region,Space)) (join:meets X Z) (p:P.region) : J X (turn X) (1,p)=Z (0,p) :=
    (j1 _ _ (link X) p).trans (join p)
  have b0 (X Z:C(Time×P.region,Space)) (p:P.region) : blend X Z (0,p)=X (0,p) :=
    (j0 _ _ p).trans (j0 _ _ p)
  have b1 (X Z:C(Time×P.region,Space)) (join:meets X Z) (p:P.region) : blend X Z (1,p)=Z (1,p) :=
    j1 _ _ (twice _ _ join) p
  have sel(t:Time) :
     (∃s:Time,∀X Z,meets X Z → ∀p,blend X Z (t,p)=X (s,p)) ∨
     (∃s:Time,∀X Z,meets X Z → ∀p,blend X Z (t,p)=K (s,X (1,p))) ∨
     (∃s:Time,∀X Z,meets X Z → ∀p,blend X Z (t,p)=Z (s,p)) := by
    rcases jat t with ⟨u,first⟩|⟨u,last⟩
    · rcases jat u with ⟨v,left⟩|⟨v,right⟩
      · exact Or.inl ⟨v,fun X Z h p=>(first _ _ (twice _ _ h) p).trans (left _ _ (link X) p)⟩
      · exact Or.inr (Or.inl ⟨v,fun X Z h p=>(first _ _ (twice _ _ h) p).trans (right _ _ (link X) p)⟩)
    · exact Or.inr (Or.inr ⟨u,fun X Z h p=>last _ _ (twice _ _ h) p⟩)

  let Z := f.comp (m.comp rev)
  have fit : meets F Z := by
    intro p
    have d := (near p).trans (half_lt_self rp)
    change K (1,F (1,p))=f (m (unitInterval.symm 0,p))
    rw [unitInterval.symm_zero,frm,k1,germ _ d]
  let M := blend F Z
  have start(p:P.region):M (0,p)=flat p.val := (b0 _ _ p).trans ((frm _).trans (congrArg (fun x:P.region=>flat x.val) (m0 p)))
  have final(p:P.region):M (1,p)=f p := by
    apply (b1 _ _ fit p).trans
    change f (m (unitInterval.symm 1,p))=f p
    rw [unitInterval.symm_one,m0]
  have length(t:Time):PreservesMaterialLengths P (fun p=>M (t,p)) := by
    intro γ
    rcases sel t with ⟨s,h⟩|⟨s,h⟩|⟨s,h⟩
    · simpa only [M,h F Z fit] using fLen s γ
    · have ed(u v:Time):edist (K (s,F (1,γ u))) (K (s,F (1,γ v)))=edist (F (1,γ u)) (F (1,γ v)) := (rigid s).edist_eq _ _
      simpa only [M,h F Z fit,eVariationOn,ed] using fLen 1 γ
    · let q : C(Time,P.region):=m.comp ((ContinuousMap.const _ (unitInterval.symm s)).prodMk γ)
      have x := (crease_lengths pat q).trans (mLen (unitInterval.symm s) γ)
      simp only [M,h F Z fit]
      change eVariationOn (fun u:Time=>f (m (unitInterval.symm s,γ u))) univ =
        eVariationOn (fun u:Time=>(γ u).val) univ
      exact x
  have contact : AllowsLayerContact P M := by
    intro ε ep
    obtain ⟨D,uc,⟨h,hp,di,agreement⟩,cl⟩:=align (ε/2) (half_pos ep)
    obtain ⟨δ,dp,control⟩:=Metric.uniformContinuous_iff.mp uc (ε/2) (half_pos ep)
    let tol:=min (min ε h) δ
    have tp:0<tol:=lt_min (lt_min ep hp) dp
    obtain ⟨E,beginE,ei,closeE⟩:=layer tol tp
    have point(z:Time×P.region):dist (E z) (flat (m z).val)<tol := by
      rw [←frm z]; exact closeE z
    have tube(z:Time×P.region):E z∈{y:Space|∃p:P.region,dist y (flat p.val)<h}:=
      ⟨m z,(point z).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    let B:=D.comp (E.comp rev)
    have matchE : meets E B := by
      intro p
      change K (1,E (1,p))=D (E (unitInterval.symm 0,p))
      rw [unitInterval.symm_zero]
      exact (agreement _ (near p) _ ((point (1,p)).trans_le ((min_le_left _ _).trans (min_le_right _ _)))).symm
    have eb(z:Time×P.region):dist (E z) (F z)<ε:=(closeE z).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have bz(z:Time×P.region):dist (B z) (Z z)<ε := by
      let v:=rev z
      have zc:dist (E v) (flat (m v).val)<δ:=(point v).trans_le (min_le_right _ _)
      exact (dist_triangle (B z) (D (flat (m v).val)) (Z z)).trans_lt (by
        change dist (D (E v)) (D (flat (m v).val))+dist (D (flat (m v).val)) (f (m v))<ε
        linarith [control zc,cl (m v)])
    refine ⟨blend E B,fun p=>(b0 _ _ p).trans (beginE p),?_,?_⟩
    · intro t
      rcases sel t with ⟨s,b⟩|⟨s,b⟩|⟨s,b⟩
      · simpa only [b E B matchE] using ei s
      · intro p q eq
        change blend E B (t,p)=blend E B (t,q) at eq
        rw [b E B matchE p,b E B matchE q] at eq
        exact ei 1 ((rigid s).injective eq)
      · intro p q eq
        change blend E B (t,p)=blend E B (t,q) at eq
        rw [b E B matchE p,b E B matchE q] at eq
        change D (E (unitInterval.symm s,p))=D (E (unitInterval.symm s,q)) at eq
        exact ei (unitInterval.symm s) (di (tube (unitInterval.symm s,p)) (tube (unitInterval.symm s,q)) eq)
    · rintro ⟨t,p⟩
      rcases sel t with ⟨s,b⟩|⟨s,b⟩|⟨s,b⟩
      · simpa only [M,b E B matchE,b F Z fit] using eb (s,p)
      · simpa only [M,b E B matchE,b F Z fit,(rigid s).dist_eq] using eb (1,p)
      · simpa only [M,b E B matchE,b F Z fit] using bz (s,p)
  have eq:(fun p:P.region=>M (1,p))=f:=funext final
  let w:Wrapping P:=⟨V,M,start,length,contact,by rwa [eq],by rwa [eq]⟩
  refine ⟨fun _=>w,M,?_,final,fun t γ=>(length t γ).ge⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep; exact Eventually.of_forall (fun n x=>by simpa [w] using ep)

end OMA.R_mo_395834_R1_H3_R1
