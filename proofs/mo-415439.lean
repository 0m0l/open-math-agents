import OMAStatements.S_mo_415439
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped BigOperators
namespace OMA.MO415439
noncomputable section
universe u
abbrev uI:=unitInterval
abbrev sU:=@Set.univ
abbrev mCB:=@Metric.closedBall
abbrev mB:=@Metric.ball
abbrev mS:=@Metric.sphere
abbrev cH:=@ContinuousMap.Homotopy
abbrev cId:=@ContinuousMap.id
abbrev sEx:=@Subtype.ext
abbrev cDR:=@continuousOn_iff_continuous_domRestrict
abbrev cMk:=@Continuous.subtype_mk
abbrev cPr:=@Continuous.prodMk
abbrev dZR:=@dist_zero_right
abbrev rNA:=@Real.norm_eq_abs
abbrev cA:=@congrArg
abbrev bSC:=@Metric.ball_subset_closedBall
abbrev sSC:=@Metric.sphere_subset_closedBall
abbrev sIU:=@Set.mem_iUnion
abbrev sI2:=@Set.mem_iUnion₂
abbrev sIn:=@Set.mem_inter_iff
abbrev sPe:=@Set.mem_preimage
abbrev sIm:=@Set.mem_image
abbrev sUn:=@Set.mem_univ
abbrev sDL:=@Set.disjoint_left
abbrev mCm:=@Metric.mem_closedBall
abbrev mBm:=@Metric.mem_ball
abbrev mSm:=@Metric.mem_sphere
abbrev fMI:=@Finset.mem_image
abbrev fMU:=@Finset.mem_univ
abbrev fMF:=@Finset.mem_filter
abbrev tSp:=TopologicalSpace
abbrev HP:=@OMA.S_mo_415439.HomotopyPullback
abbrev cwM (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.map (C:=(Set.univ:Set X))
abbrev cwC (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.cell (Set.univ:Set X)
abbrev cwO (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.RelCWComplex.openCell (C:=(Set.univ:Set X))
abbrev cwK (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.RelCWComplex.closedCell (C:=(Set.univ:Set X))
abbrev cwCO (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.continuousOn (C:=(Set.univ:Set X))
abbrev cwCS (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.continuousOn_symm (C:=(Set.univ:Set X))
abbrev cwSE (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.source_eq (C:=(Set.univ:Set X))
abbrev cwMT (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.mapsTo' (C:=(Set.univ:Set X))
abbrev cwPD (X:Type u) [tSp X] [Topology.CWComplex (Set.univ:Set X)]:=Topology.CWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X))
lemma cV {α:Type*} [tSp α] {p:α→Prop}:Continuous (Subtype.val:Subtype p→α):=continuous_subtype_val
lemma cK {α β:Type*} [tSp α] [tSp β] {b:β}:Continuous fun _:α=>b:=continuous_const
lemma cF {α β:Type*} [tSp α] [tSp β]:Continuous (Prod.fst:α×β→α):=continuous_fst
lemma cS {α β:Type*} [tSp α] [tSp β]:Continuous (Prod.snd:α×β→β):=continuous_snd
lemma cI {α:Type*} [tSp α]:Continuous (id:α→α):=continuous_id
section
lemma Q0r {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso f] :
  OMA.S_mo_415439.homotopyInvertible f.hom:=by
 let g : C(Y,X):=(inv f).hom
 have hfg : g.comp f.hom=cId X:=by
  ext x
  change (f ≫ inv f) x=x
  simp
 have hgf : f.hom.comp g=cId Y:=by
  ext y
  change (inv f ≫ f) y=y
  simp
 exact ⟨{
  toFun:=f.hom
  invFun:=g
  left_inv:=⟨ContinuousMap.Homotopy.cast (ContinuousMap.Homotopy.refl _) hfg.symm rfl⟩
  right_inv:=⟨ContinuousMap.Homotopy.cast (ContinuousMap.Homotopy.refl _) hgf.symm rfl⟩
 },rfl⟩
lemma Zn {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
  OMA.S_mo_415439.realizesEquivalence f:=by
 exact Q0r (SSet.toTop.map f)
lemma Q1m {X Y Z : Type u} [tSp X] [tSp Y]
  [tSp Z] {f : C(X,Y)} {g : C(Y,Z)}
  (hf : OMA.S_mo_415439.homotopyInvertible f)
  (hg : OMA.S_mo_415439.homotopyInvertible g) :
  OMA.S_mo_415439.homotopyInvertible (g.comp f):=by
 rcases hf with ⟨ef,hef⟩
 rcases hg with ⟨eg,heg⟩
 refine ⟨ef.trans eg,?_⟩
 ext x
 change eg.toFun (ef.toFun x)=g (f x)
 rw [hef,heg]
end
section
structure DiscWrap (α : Type u) where
 val : α
instance (α : Type u) : tSp (DiscWrap α):=⊥
instance (α : Type u) : DiscreteTopology (DiscWrap α):=⟨rfl⟩
structure CoSmallWrap (B : Type u) where
 val : Set B
instance coSmallTopology (B : Type u) [hB : Fact (Cardinal.aleph0≤ Cardinal.mk B)] :
  tSp (CoSmallWrap B) where
 IsOpen U:=U=∅∨Cardinal.mk (Uᶜ : Set (CoSmallWrap B))≤ Cardinal.mk B
 isOpen_univ:=Or.inr (by simp)
 isOpen_inter U V hU hV:=by
  rcases hU with rfl | hU
  ·left;simp
  rcases hV with rfl | hV
  ·left;simp
  right
  have hsub : (U∩V)ᶜ=Uᶜ∪Vᶜ:=Set.compl_inter U V
  rw [hsub]
  calc
   Cardinal.mk (Uᶜ∪Vᶜ : Set (CoSmallWrap B))
    ≤ Cardinal.mk (Uᶜ : Set (CoSmallWrap B))+Cardinal.mk (Vᶜ : Set (CoSmallWrap B)) :=
      Cardinal.mk_union_le Uᶜ Vᶜ
   _≤ Cardinal.mk B+Cardinal.mk B:=add_le_add hU hV
   _=Cardinal.mk B:=Cardinal.add_eq_self hB.out
 isOpen_sUnion S hS:=by
  by_cases hne : ∃ U∈S,U≠∅
  ·rcases hne with ⟨U,hUS,hU0⟩
   right
   have hU : Cardinal.mk (Uᶜ : Set (CoSmallWrap B))≤ Cardinal.mk B :=
    (hS U hUS).resolve_left hU0
   have hsub : (⋃₀ S)ᶜ⊆Uᶜ:=Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS)
   exact (Cardinal.mk_le_mk_of_subset hsub).trans hU
  ·left
   ext x
   simp only [Set.mem_sUnion,Set.mem_empty_iff_false,iff_false,not_exists,not_and]
   intro U hUS hx
   apply hne
   exact ⟨U,hUS,Set.nonempty_iff_ne_empty.mp ⟨x,hx⟩⟩
lemma Q2g (B : Type u) [hB : Fact (Cardinal.aleph0≤ Cardinal.mk B)] :
  PreconnectedSpace (CoSmallWrap B):=by
 refine ⟨fun U V hU hV _ hUne hVne=>?_⟩
 rw [Set.univ_inter] at hUne hVne
 have hUc : Cardinal.mk (Uᶜ : Set (CoSmallWrap B))≤ Cardinal.mk B :=
  hU.resolve_left (Set.nonempty_iff_ne_empty.mp hUne)
 have hVc : Cardinal.mk (Vᶜ : Set (CoSmallWrap B))≤ Cardinal.mk B :=
  hV.resolve_left (Set.nonempty_iff_ne_empty.mp hVne)
 by_contra hdisj
 have hcompl : (Uᶜ∪Vᶜ : Set (CoSmallWrap B))=sU:=by
  ext x
  simp only [Set.mem_union,Set.mem_compl_iff,sUn,iff_true]
  by_contra hx
  push Not at hx
  exact hdisj ⟨x,trivial,hx.1,hx.2⟩
 have hcard : Cardinal.mk (CoSmallWrap B)≤ Cardinal.mk B:=by
  calc
   Cardinal.mk (CoSmallWrap B)
    =Cardinal.mk (sU : Set (CoSmallWrap B)):=(Cardinal.mk_univ).symm
   _=Cardinal.mk (Uᶜ∪Vᶜ : Set (CoSmallWrap B)):=by rw [hcompl]
   _≤ Cardinal.mk (Uᶜ : Set (CoSmallWrap B))+Cardinal.mk (Vᶜ : Set (CoSmallWrap B)) :=
      Cardinal.mk_union_le Uᶜ Vᶜ
   _≤ Cardinal.mk B+Cardinal.mk B:=add_le_add hUc hVc
   _=Cardinal.mk B:=Cardinal.add_eq_self hB.out
 have heq : Cardinal.mk (CoSmallWrap B)=Cardinal.mk (Set B) :=
  Cardinal.mk_congr ⟨CoSmallWrap.val,CoSmallWrap.mk,fun _=>rfl,fun _=>rfl⟩
 rw [heq,Cardinal.mk_set] at hcard
 exact not_lt_of_ge hcard (Cardinal.cantor (Cardinal.mk B))
theorem noSmallConservativeFamily_proof : OMA.S_mo_415439.NoSmallConservativeFamily.{u}:=by
 intro ι G
 let B : Type u :=
  ULift.{u} ℕ ⊕ Σ (i : ι) (n : ℕ),(SimplexCategory.toTop₀.obj (SimplexCategory.mk n))×G i
 have hB : Cardinal.aleph0≤ Cardinal.mk B:=by
  have h0 : (Cardinal.aleph0 : Cardinal.{u})=Cardinal.mk (ULift.{u} ℕ):=by
   simp
  rw [h0]
  exact Cardinal.mk_le_of_injective Sum.inl_injective
 have : Fact (Cardinal.aleph0≤ Cardinal.mk B):=⟨hB⟩
 let X : TopCat.{u}:=TopCat.of (DiscWrap (Set B))
 let Y : TopCat.{u}:=TopCat.of (CoSmallWrap B)
 let f : X ⟶ Y:=TopCat.ofHom ⟨fun x=>⟨x.val⟩,continuous_of_discreteTopology⟩
 refine ⟨X,Y,f,?_,?_⟩
 ·rintro ⟨e,he⟩
  have : PreconnectedSpace (CoSmallWrap B):=Q2g B
  have hconst : ∀ y : CoSmallWrap B,e.invFun y=e.invFun ⟨∅⟩:=by
   intro y
   have hclopen : IsClopen (e.invFun ⁻¹' {e.invFun ⟨∅⟩}) :=
    (isClopen_discrete _).preimage e.invFun.continuous
   have hne : (e.invFun ⁻¹' {e.invFun ⟨∅⟩}).Nonempty:=⟨⟨∅⟩,rfl⟩
   have huniv : e.invFun ⁻¹' {e.invFun ⟨∅⟩}=sU :=
    hclopen.eq_univ hne
   have hy : y∈e.invFun ⁻¹' {e.invFun ⟨∅⟩}:=by rw [huniv];trivial
   exact hy
  let a : DiscWrap (Set B):=e.invFun ⟨∅⟩
  have hex : ∃ b : DiscWrap (Set B),b≠a:=by
   by_cases h0 : a.val=∅
   ·refine ⟨⟨sU⟩,?_⟩
    intro h
    have h1 : (sU : Set B)=∅:=by
     have:=cA DiscWrap.val h
     simp [h0] at this
    have hmem : (Sum.inl (ULift.up 0) : B)∈(∅ : Set B):=by
     rw [← h1];trivial
    exact hmem
   ·refine ⟨⟨∅⟩,?_⟩
    intro h
    exact h0 (cA DiscWrap.val h).symm
  rcases hex with ⟨b,hba⟩
  rcases e.left_inv with ⟨H⟩
  let path : C(uI,DiscWrap (Set B)) :=
   ⟨fun t=>H (t,b),H.continuous.comp (cI.prodMk cK)⟩
  have hpath_const : path 0=path 1:=by
   have hclopen : IsClopen (path ⁻¹' {path 0}) :=
    (isClopen_discrete _).preimage path.continuous
   have huniv : path ⁻¹' {path 0}=sU :=
    hclopen.eq_univ ⟨0,rfl⟩
   have h1 : (1 : uI)∈path ⁻¹' {path 0}:=by rw [huniv];trivial
   exact h1.symm
  have h0 : path 0=a:=by
   change H (0,b)=a
   rw [H.apply_zero b]
   exact hconst (e.toFun b)
  have h1 : path 1=b:=by
   change H (1,b)=b
   rw [H.apply_one b]
   rfl
  exact hba (h1.symm.trans (hpath_const.symm.trans h0))
 ·intro i
  have hiso : IsIso ((OMA.S_mo_415439.mappingFunctor (G i)).map f):=by
   rw [NatTrans.isIso_iff_isIso_app]
   intro n
   rw [CategoryTheory.isIso_iff_bijective]
   let Dom:=(SimplexCategory.toTop₀.obj n.unop)×G i
   constructor
   ·intro (g₁ : C(Dom,DiscWrap (Set B))) (g₂ : C(Dom,DiscWrap (Set B))) h
    apply ContinuousMap.ext
    intro p
    have h' : f.hom.comp g₁=f.hom.comp g₂:=h
    have hp : (⟨(g₁ p).val⟩ : CoSmallWrap B)=⟨(g₂ p).val⟩ :=
     ContinuousMap.congr_fun h' p
    have hval : (g₁ p).val=(g₂ p).val:=cA CoSmallWrap.val hp
    rcases h1 : g₁ p with ⟨v₁⟩
    rcases h2 : g₂ p with ⟨v₂⟩
    rw [h1,h2] at hval
    exact cA DiscWrap.mk hval
   ·intro (g : C(Dom,CoSmallWrap B))
    let S : Set (Set B):=Set.range (fun p=>(g p).val)
    have hS : Cardinal.mk S≤ Cardinal.mk B:=by
     have h1 : Cardinal.mk S≤ Cardinal.mk Dom :=
      Cardinal.mk_range_le
     have hinj : Function.Injective
       (fun p : Dom=>(Sum.inr ⟨i,n.unop.len,p⟩ : B)):=by
      intro p₁ p₂ h
      have h':=Sum.inr.inj h
      have h'':=eq_of_heq (Sigma.mk.inj_iff.mp h').2
      exact eq_of_heq (Sigma.mk.inj_iff.mp h'').2
     exact h1.trans (Cardinal.mk_le_of_injective hinj)
    have hg_cont : Continuous (fun p : Dom=>(⟨(g p).val⟩ : DiscWrap (Set B))):=by
     rw [continuous_discrete_rng]
     intro x
     let U : Set (CoSmallWrap B):={y | y.val∉S \ {x.val}}
     have hU_open : IsOpen U:=by
      right
      have hUc : Uᶜ={y : CoSmallWrap B | y.val∈S \ {x.val}}:=by
       ext y;simp [U]
      rw [hUc]
      have hinj : Function.Injective
        (fun y : {y : CoSmallWrap B | y.val∈S \ {x.val}} =>
         (⟨y.1.val,y.2.1⟩ : S)):=by
       intro y₁ y₂ h
       apply sEx
       cases y₁ with | mk y₁ hy₁ =>
       cases y₂ with | mk y₂ hy₂ =>
       cases y₁;cases y₂
       have:=cA Subtype.val h
       simpa using this
      exact (Cardinal.mk_le_of_injective hinj).trans hS
     have hpre : (fun p : Dom=>(⟨(g p).val⟩ : DiscWrap (Set B))) ⁻¹' {x}=g ⁻¹' U:=by
      ext p
      simp only [sPe,Set.mem_singleton_iff,U,Set.mem_ofPred_eq,
       Set.mem_sdiff,not_and,not_not]
      constructor
      ·intro h _
       exact cA DiscWrap.val h
      ·intro h
       have hmem : (g p).val∈S:=⟨p,rfl⟩
       cases x
       simp [h hmem]
     rw [hpre]
     exact hU_open.preimage g.continuous
    refine ⟨(⟨fun p=>⟨(g p).val⟩,hg_cont⟩ : C(Dom,DiscWrap (Set B))),?_⟩
    apply ContinuousMap.ext
    intro p
    rfl
  exact Zn ((OMA.S_mo_415439.mappingFunctor (G i)).map f)
end
section
lemma X9 {P : Type u} [PartialOrder P]
  {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered P κ]
  {α : Type u} (hα : Cardinal.mk α< κ) (f : α→ P) :
  ∃ q : P,∀ a : α,f a≤ q:=by
 have hlt : HasCardinalLT (Arrow (Discrete α)) κ:=by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  have heq : Cardinal.mk (Arrow (Discrete α))=Cardinal.mk α:=by
   refine Cardinal.mk_congr
    ⟨fun arr=>arr.left.as,
    fun a=>Arrow.mk (𝟙 (Discrete.mk a)),
    ?_,fun _=>rfl⟩
   intro arr
   cases arr with | mk left right hom =>
   cases left with | mk l =>
   cases right with | mk r =>
   have hlr : l=r:=Discrete.eq_of_hom hom
   subst hlr
   have hhom : hom=𝟙 (Discrete.mk l):=Subsingleton.elim _ _
   subst hhom
   rfl
  rw [heq]
  exact hα
 obtain ⟨c⟩:=IsCardinalFiltered.nonempty_cocone (Discrete.functor f) hlt
 refine ⟨c.pt,fun a=>?_⟩
 exact leOfHom (c.ι.app (Discrete.mk a))
lemma Q05 {P : Type u} [PartialOrder P]
  {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered P κ]
  (hκ : Cardinal.aleph0≤ κ) : IsFiltered P:=by
 have hfin : ∀ n : ℕ,Cardinal.mk (ULift.{u} (Fin n))< κ:=by
  intro n
  rw [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast]
  exact (Cardinal.natCast_lt_aleph0 (n:=n)).trans_le hκ
 have hne : Nonempty P:=by
  obtain ⟨q,_⟩:=X9 (P:=P) (hfin 0)
   (fun x : ULift.{u} (Fin 0)=>x.down.elim0)
  exact ⟨q⟩
 have hfoe : IsFilteredOrEmpty P :=
  {cocone_objs:=fun x y=>by
    obtain ⟨q,hq⟩:=X9 (hfin 2)
     (fun i : ULift.{u} (Fin 2)=>if i.down=0 then x else y)
    exact ⟨q,homOfLE (hq ⟨0⟩),homOfLE (hq ⟨1⟩),trivial⟩
   cocone_maps:=fun x y f g=>⟨y,𝟙 y,Subsingleton.elim _ _⟩ }
 exact { toIsFilteredOrEmpty:=hfoe,nonempty:=hne }
theorem hasRank_proof : ∀ X : TopCat.{u},OMA.S_mo_415439.HasRank X:=by
 intro X
 let κ : Cardinal.{u} :=
  Order.succ (max Cardinal.aleph0
   (Cardinal.mk (Σ n : ℕ,(SimplexCategory.toTop₀.obj (SimplexCategory.mk n))×X)))
 have hκ_reg : κ.IsRegular:=Cardinal.isRegular_succ (le_max_left _ _)
 have hκ_inf : Cardinal.aleph0≤ κ:=(le_max_left _ _).trans (Order.le_succ _)
 refine ⟨κ,hκ_reg,?_⟩
 let _ : Fact κ.IsRegular:=⟨hκ_reg⟩
 intro P _ _ D
 have : IsFiltered P:=Q05 hκ_inf
 have hiso : IsIso (OMA.S_mo_415439.DirectedBar.comparison D X):=by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let ev : SSet.{u} ⥤ Type u:=(evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  let F:=OMA.S_mo_415439.DirectedBar.lowerDiagram D ⋙ OMA.S_mo_415439.mappingFunctor X
  let c : Cocone (F ⋙ ev):=ev.mapCocone (colimit.cocone F)
  have hc : IsColimit c:=isColimitOfPreserves ev (colimit.isColimit F)
  let desc : c.pt ⟶ (OMA.S_mo_415439.mapping X (TopCat.of (OMA.S_mo_415439.DirectedBar.Bar D))).obj n :=
   (OMA.S_mo_415439.DirectedBar.comparison D X).app n
  have hdesc : ∀ p : P,c.ι.app p ≫ desc =
    ((OMA.S_mo_415439.mappingFunctor X).map
     ((OMA.S_mo_415439.DirectedBar.inclusionCone D).ι.app p)).app n:=by
   intro p
   have h:=cA (fun η=>η.app n)
    (colimit.ι_desc ((OMA.S_mo_415439.mappingFunctor X).mapCocone
     (OMA.S_mo_415439.DirectedBar.inclusionCone D)) p)
   exact h
  rw [CategoryTheory.isIso_iff_bijective]
  let Dom:=(SimplexCategory.toTop₀.obj n.unop)×X
  constructor
  ·intro x₁ x₂ hx
   obtain ⟨p₁,g₁,rfl⟩:=Types.jointly_surjective_of_isColimit hc x₁
   obtain ⟨p₂,g₂,rfl⟩:=Types.jointly_surjective_of_isColimit hc x₂
   let q:=IsFiltered.max p₁ p₂
   have h1 : (c.ι.app p₁ ≫ desc) g₁=(c.ι.app p₂ ≫ desc) g₂:=hx
   rw [hdesc p₁,hdesc p₂] at h1
   let g₁' : C(Dom,OMA.S_mo_415439.DirectedBar.lowerBar D p₁):=g₁
   let g₂' : C(Dom,OMA.S_mo_415439.DirectedBar.lowerBar D p₂):=g₂
   have h1' :
     ((OMA.S_mo_415439.DirectedBar.inclusionCone D).ι.app p₁).hom.comp g₁' =
     ((OMA.S_mo_415439.DirectedBar.inclusionCone D).ι.app p₂).hom.comp g₂':=h1
   have hval : ∀ z : Dom,(g₁' z).val=(g₂' z).val:=fun z =>
    ContinuousMap.congr_fun h1' z
   let i₁ : p₁ ⟶ q:=IsFiltered.leftToMax p₁ p₂
   let i₂ : p₂ ⟶ q:=IsFiltered.rightToMax p₁ p₂
   have hmap : (F ⋙ ev).map i₁ g₁=(F ⋙ ev).map i₂ g₂:=by
    apply ContinuousMap.ext
    intro z
    apply sEx
    exact hval z
   calc
    c.ι.app p₁ g₁=c.ι.app q ((F ⋙ ev).map i₁ g₁):=by
     rw [← ConcreteCategory.comp_apply,c.w i₁]
    _=c.ι.app q ((F ⋙ ev).map i₂ g₂):=by rw [hmap]
    _=c.ι.app p₂ g₂:=by
     rw [← ConcreteCategory.comp_apply,c.w i₂]
  ·intro (g : C(Dom,OMA.S_mo_415439.DirectedBar.Bar D))
   have hcard_dom : Cardinal.mk Dom< κ:=by
    have hinj : Function.Injective
      (fun z : Dom =>
       (⟨n.unop.len,z⟩ :
        Σ m : ℕ,(SimplexCategory.toTop₀.obj (SimplexCategory.mk m))×X)):=by
     intro a b h
     exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hle : Cardinal.mk Dom ≤
      Cardinal.mk (Σ m : ℕ,(SimplexCategory.toTop₀.obj (SimplexCategory.mk m))×X) :=
     Cardinal.mk_le_of_injective hinj
    exact (hle.trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
   have hrep : ∀ z : Dom,
     ∃ p : P,g z∈OMA.S_mo_415439.DirectedBar.lowerBar D p:=by
    intro z
    obtain ⟨⟨m,c_ch,x_pt,t_pt⟩,hq⟩:=Quot.exists_rep (g z)
    refine ⟨c_ch (Fin.last m),m,c_ch,x_pt,t_pt,?_,hq⟩
    intro i
    exact c_ch.monotone (Fin.le_last i)
   choose pf hpf using hrep
   obtain ⟨q,hq⟩:=X9 hcard_dom pf
   have hgq : ∀ z : Dom,g z∈OMA.S_mo_415439.DirectedBar.lowerBar D q:=by
    intro z
    rcases hpf z with ⟨m,c_ch,x_pt,t_pt,hc_le,hpt⟩
    exact ⟨m,c_ch,x_pt,t_pt,fun i=>(hc_le i).trans (hq z),hpt⟩
   let g' : C(Dom,OMA.S_mo_415439.DirectedBar.lowerBar D q) :=
    ⟨fun z=>⟨g z,hgq z⟩,g.continuous.subtype_mk hgq⟩
   refine ⟨c.ι.app q g',?_⟩
   change (c.ι.app q ≫ desc) g'=g
   rw [hdesc q]
   apply ContinuousMap.ext
   intro z
   rfl
 exact Zn (OMA.S_mo_415439.DirectedBar.comparison D X)
end
section
open SSet
section
lemma Ql {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  (f : X→ Y) (s : _root_.stdSimplex ℝ X) (j : Y) :
  (_root_.stdSimplex.map f s).1 j=∑ i : X,if f i=j then s.1 i else 0:=by
 change (FunOnFinite.linearMap ℝ ℝ f) s.1 j=_
 simp [FunOnFinite.linearMap,Finsupp.lmapDomain,Finsupp.mapDomain,Finsupp.sum_fintype,
  Finsupp.single_apply,eq_comm]
def Qz (A : SSet.{u}) (c : Fin 2) :
  A ⟶ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) where
 app n:=TypeCat.ofHom (fun _ =>
  SSet.stdSimplex.objEquiv.symm
   (SimplexCategory.Hom.mk (OrderHom.const (Fin (n.unop.len+1)) c)))
 naturality _ _ _:=by
  ext _
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl
def Qr (A : SSet.{u}) (c : Fin 2) :
  A ⟶ A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) :=
 prod.lift (𝟙 A) (Qz A c)
lemma Q35 {A B : SSet.{u}} (f : A ⟶ B) (c : Fin 2) :
  f ≫ Qr B c=Qr A c ≫ prod.map f (𝟙 _):=by
 apply prod.hom_ext
 ·rw [Qr,Qr,Category.assoc,Category.assoc,prod.map_fst,
   prod.lift_fst_assoc,prod.lift_fst,Category.comp_id,Category.id_comp]
 ·simp only [Qr,Category.assoc,prod.lift_snd,prod.map_snd,Category.comp_id]
  ext n x
  rfl
def Zm (n : ℕ) (k : Fin (n+1)) :
  SimplexCategory.mk (n+1) ⟶ SimplexCategory.mk n :=
 SimplexCategory.σ k
def Q0s (n : ℕ) (k : Fin (n+1)) :
  SimplexCategory.mk (n+1) ⟶ SimplexCategory.mk 1 :=
 SimplexCategory.Hom.mk
  ⟨fun j=>if j.val≤ k.val then 0 else 1,by
   intro a b hab
   dsimp only
   split_ifs with ha hb hb
   ·exact le_rfl
   ·exact Fin.zero_le 1
   ·exfalso
    exact ha (Nat.le_trans hab hb)
   ·exact le_rfl⟩
def QN (n : ℕ) (k : Fin (n+1)) :
  SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n+1)) ⟶
   SSet.stdSimplex.{u}.obj (SimplexCategory.mk n) ⨯
    SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) :=
 prod.lift (SSet.stdSimplex.{u}.map (Zm n k))
  (SSet.stdSimplex.{u}.map (Q0s n k))
def Qx {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) (k : Fin (n+1)) : ℝ :=
 ∑ i : Fin (n+1),if i.val< k.val then u.1 i else 0
def Qp {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) (k : Fin (n+1)) : ℝ :=
 ∑ i : Fin (n+1),if i.val≤ k.val then u.1 i else 0
lemma ZF {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) :
  Qx u 0=0:=by
 simp [Qx]
lemma Zh {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) :
  Qp u (Fin.last n)=1:=by
 unfold Qp
 have h : ∀ i : Fin (n+1),i.val≤ (Fin.last n).val:=fun i=>Nat.le_of_lt_succ i.isLt
 have heq : (∑ i : Fin (n+1),if i.val≤ (Fin.last n).val then u.1 i else 0) =
   ∑ i : Fin (n+1),u.1 i :=
  Finset.sum_congr rfl fun i _=>if_pos (h i)
 rw [heq,u.2.2]
lemma XI {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) (k : Fin (n+1)) :
  Qp u k - Qx u k=u.1 k:=by
 unfold Qp Qx
 rw [← Finset.sum_sub_distrib]
 rw [Finset.sum_eq_single k]
 ·simp
 ·intro i _ hik
  have hne : i.val≠k.val:=fun h=>hik (Fin.ext h)
  by_cases hlt : i.val< k.val
  ·simp [hlt,le_of_lt hlt]
  ·have hle : ¬ i.val≤ k.val:=fun h=>hlt (lt_of_le_of_ne h hne)
   simp [hlt,hle]
 ·intro hk;exact (hk (fMU k)).elim
lemma XV {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1)))
  (k : Fin (n+1)) (hk : k.val+1< n+1) :
  Qp u k=Qx u ⟨k.val+1,hk⟩:=by
 unfold Qp Qx
 congr 1
 ext i
 simp
lemma Q3l {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1))) (k : Fin (n+1)) :
  Qx u k≤ Qp u k:=by
 linarith [XI u k,u.2.1 k]
lemma Q3q {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1)))
  {k m : Fin (n+1)} (h : k≤ m) :
  Qp u k≤ Qp u m:=by
 unfold Qp
 apply Finset.sum_le_sum
 intro i _
 split_ifs with h1 h2 h2
 ·exact le_rfl
 ·exfalso;exact h2 (le_trans h1 h)
 ·exact u.2.1 i
 ·exact le_rfl
lemma Q1r {n : ℕ} (u : _root_.stdSimplex ℝ (Fin (n+1)))
  {k m : Fin (n+1)} (h : k< m) :
  Qp u k≤ Qx u m:=by
 unfold Qp Qx
 apply Finset.sum_le_sum
 intro i _
 split_ifs with h1 h2 h2
 ·exact le_rfl
 ·exfalso;exact h2 (lt_of_le_of_lt h1 h)
 ·exact u.2.1 i
 ·exact le_rfl
def QE (n : ℕ) (k : Fin (n+1)) :
  Set (_root_.stdSimplex ℝ (Fin (n+1))×uI) :=
 {p | Qx p.1 k≤ 1 - (p.2 : ℝ)∧1 - (p.2 : ℝ)≤ Qp p.1 k }
lemma Q07 (n : ℕ) (k : Fin (n+1)) :
  Continuous (fun u : _root_.stdSimplex ℝ (Fin (n+1))=>Qx u k):=by
 unfold Qx
 refine continuous_finsetSum _ fun i _=>?_
 by_cases h : i.val< k.val
 ·simp only [h,ite_true]
  exact (continuous_apply i).comp cV
 ·simp only [h,ite_false]
  exact cK
lemma Q01 (n : ℕ) (k : Fin (n+1)) :
  Continuous (fun u : _root_.stdSimplex ℝ (Fin (n+1))=>Qp u k):=by
 unfold Qp
 refine continuous_finsetSum _ fun i _=>?_
 by_cases h : i.val≤ k.val
 ·simp only [h,ite_true]
  exact (continuous_apply i).comp cV
 ·simp only [h,ite_false]
  exact cK
lemma Q2f (n : ℕ) (k : Fin (n+1)) :
  IsClosed (QE n k):=by
 have h1 : Continuous (fun p : _root_.stdSimplex ℝ (Fin (n+1))×uI =>
   Qx p.1 k):=(Q07 n k).comp cF
 have h2 : Continuous (fun p : _root_.stdSimplex ℝ (Fin (n+1))×uI =>
   Qp p.1 k):=(Q01 n k).comp cF
 have h3 : Continuous (fun p : _root_.stdSimplex ℝ (Fin (n+1))×uI =>
   1 - (p.2 : ℝ)):=cK.sub (cV.comp cS)
 exact (isClosed_le h1 h3).inter (isClosed_le h3 h2)
lemma XU {n : ℕ}
  (p : _root_.stdSimplex ℝ (Fin (n+1))×uI) :
  ∃ k : Fin (n+1),p∈QE n k:=by
 classical
 let s : ℝ:=1 - (p.2 : ℝ)
 have hs0 : 0≤ s:=sub_nonneg.mpr p.2.2.2
 have hs1 : s≤ 1:=sub_le_self 1 p.2.2.1
 let P : Fin (n+1)→ Prop:=fun j=>s≤ Qp p.1 j
 have hex : ∃ k : Fin (n+1),P k :=
  ⟨Fin.last n,by show s≤ Qp p.1 (Fin.last n);rw [Zh];exact hs1⟩
 let k : Fin (n+1):=Fin.find P hex
 have hk_spec : s≤ Qp p.1 k:=Fin.find_spec hex
 refine ⟨k,?_,hk_spec⟩
 by_cases hk0 : k.val=0
 ·have : k=0:=Fin.ext hk0
  rw [this,ZF]
  exact hs0
 ·let kprev : Fin (n+1):=⟨k.val - 1,by omega⟩
  have hlt : kprev< k:=by
   show k.val - 1< k.val
   omega
  have hnot : ¬ s≤ Qp p.1 kprev:=Fin.find_min hex hlt
  have heq : Qp p.1 kprev=Qx p.1 k:=by
   have hk' : kprev.val+1< n+1:=by
    show k.val - 1+1< n+1
    omega
   have h1:=XV p.1 kprev hk'
   have h2 : (⟨kprev.val+1,hk'⟩ : Fin (n+1))=k:=Fin.ext (by
    show k.val - 1+1=k.val;omega)
   rwa [h2] at h1
  rw [← heq]
  exact le_of_not_ge hnot
def Q9 {n : ℕ} (k : Fin (n+1))
  (p : _root_.stdSimplex ℝ (Fin (n+1))×uI) (j : Fin (n+2)) : ℝ :=
 if h1 : j.val< k.val then p.1.1 ⟨j.val,by omega⟩
 else if h2 : j.val=k.val then (1 - (p.2 : ℝ)) - Qx p.1 k
 else if h3 : j.val=k.val+1 then Qp p.1 k - (1 - (p.2 : ℝ))
 else p.1.1 ⟨j.val - 1,by omega⟩
lemma Q2m {n : ℕ} (k : Fin (n+1))
  (p : _root_.stdSimplex ℝ (Fin (n+1))×uI) (hp : p∈QE n k) :
  Q9 k p∈_root_.stdSimplex ℝ (Fin (n+2)):=by
 constructor
 ·intro j
  unfold Q9
  split_ifs with h1 h2 h3
  ·exact p.1.2.1 _
  ·exact sub_nonneg.mpr hp.1
  ·exact sub_nonneg.mpr hp.2
  ·exact p.1.2.1 _
 ·have hsplit :
    ∑ j : Fin (n+2),Q9 k p j =
    ∑ i : Fin (n+1),p.1.1 i:=by
   let k0 : Fin (n+2):=⟨k.val,by omega⟩
   let k1 : Fin (n+2):=⟨k.val+1,by omega⟩
   have hk0_val : k0.val=k.val:=rfl
   have hk1_val : k1.val=k.val+1:=rfl
   have hk01 : k0≠k1:=fun h=>by
    have:=cA Fin.val h;rw [hk0_val,hk1_val] at this;omega
   have hsum_k :
     Q9 k p k0+Q9 k p k1=p.1.1 k:=by
    have h0 : Q9 k p k0=(1 - (p.2 : ℝ)) - Qx p.1 k:=by
     unfold Q9
     simp [hk0_val]
    have h1 : Q9 k p k1=Qp p.1 k - (1 - (p.2 : ℝ)):=by
     unfold Q9
     simp only [hk1_val]
     have ha : ¬ k.val+1< k.val:=by omega
     simp [ha]
    rw [h0,h1]
    linarith [XI p.1 k]
   have h1 :
     ∑ j : Fin (n+2),Q9 k p j =
      Q9 k p k0+Q9 k p k1 +
       ∑ j∈(Finset.univ.erase k0).erase k1,Q9 k p j:=by
    rw [← Finset.add_sum_erase _ _ (fMU k0)]
    have hk1_mem : k1∈Finset.univ.erase k0 :=
     Finset.mem_erase.mpr ⟨hk01.symm,fMU k1⟩
    rw [← Finset.add_sum_erase _ _ hk1_mem,add_assoc]
   rw [h1,hsum_k,← Finset.add_sum_erase _ _ (fMU k)]
   congr 1
   refine Finset.sum_bij (fun j hj =>
    if hlt : j.val< k.val then (⟨j.val,by omega⟩ : Fin (n+1))
    else (⟨j.val - 1,by
     have hj0 : j≠k0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
     have hj1 : j≠k1:=(Finset.mem_erase.mp hj).1
     have : j.val≠k.val:=fun h=>hj0 (Fin.ext (by rw [hk0_val];exact h))
     have : j.val≠k.val+1:=fun h=>hj1 (Fin.ext (by rw [hk1_val];exact h))
     omega⟩ : Fin (n+1))) ?_ ?_ ?_ ?_
   ·intro j hj
    have hj0 : j.val≠k.val:=fun h =>
     (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext (by rw [hk0_val];exact h))
    have hj1 : j.val≠k.val+1:=fun h =>
     (Finset.mem_erase.mp hj).1 (Fin.ext (by rw [hk1_val];exact h))
    simp only [Finset.mem_erase,fMU,and_true]
    split_ifs with hlt
    ·intro heq;have:=cA Fin.val heq;simp only at this;omega
    ·intro heq;have:=cA Fin.val heq;simp only at this;omega
   ·intro j₁ hj₁ j₂ hj₂ heq
    have hj10 : j₁.val≠k.val:=fun h =>
     (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext (by rw [hk0_val];exact h))
    have hj11 : j₁.val≠k.val+1:=fun h =>
     (Finset.mem_erase.mp hj₁).1 (Fin.ext (by rw [hk1_val];exact h))
    have hj20 : j₂.val≠k.val:=fun h =>
     (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext (by rw [hk0_val];exact h))
    have hj21 : j₂.val≠k.val+1:=fun h =>
     (Finset.mem_erase.mp hj₂).1 (Fin.ext (by rw [hk1_val];exact h))
    have hval:=cA Fin.val heq
    split_ifs at hval with h1 h2 h2
    ·exact Fin.ext hval
    ·dsimp only at hval;omega
    ·dsimp only at hval;omega
    ·dsimp only at hval;exact Fin.ext (by omega)
   ·intro i hi
    have hik : i.val≠k.val:=fun h=>(Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hlt : i.val< k.val
    ·refine ⟨⟨i.val,by omega⟩,?_,?_⟩
     ·simp only [Finset.mem_erase,fMU,and_true]
      refine ⟨fun h=>?_,fun h=>?_⟩
      ·have:=cA Fin.val h;rw [hk1_val] at this;dsimp only at this;omega
      ·have:=cA Fin.val h;rw [hk0_val] at this;dsimp only at this;omega
     ·simp [hlt]
    ·refine ⟨⟨i.val+1,by omega⟩,?_,?_⟩
     ·simp only [Finset.mem_erase,fMU,and_true]
      refine ⟨fun h=>?_,fun h=>?_⟩
      ·have:=cA Fin.val h;rw [hk1_val] at this;dsimp only at this;omega
      ·have:=cA Fin.val h;rw [hk0_val] at this;dsimp only at this;omega
     ·have hnot : ¬ i.val+1< k.val:=by omega
      simp [hnot]
   ·intro j hj
    have hj0 : j.val≠k.val:=fun h =>
     (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext (by rw [hk0_val];exact h))
    have hj1 : j.val≠k.val+1:=fun h =>
     (Finset.mem_erase.mp hj).1 (Fin.ext (by rw [hk1_val];exact h))
    unfold Q9
    split_ifs with hlt <;> simp_all
  rw [hsplit,p.1.2.2]
def Xz {n : ℕ} (k : Fin (n+1))
  (p : QE n k) : _root_.stdSimplex ℝ (Fin (n+2)) :=
 ⟨Q9 k p.1,Q2m k p.1 p.2⟩
lemma Q1t (n : ℕ) (k : Fin (n+1)) :
  Continuous (Xz (n:=n) k):=by
 refine cMk ?_ _
 refine continuous_pi fun j=>?_
 unfold Q9
 split_ifs with h1 h2 h3
 ·exact ((continuous_apply _).comp cV).comp (cF.comp cV)
 ·exact (cK.sub (cV.comp (cS.comp cV))).sub
   ((Q07 n k).comp (cF.comp cV))
 ·exact ((Q01 n k).comp (cF.comp cV)).sub
   (cK.sub (cV.comp (cS.comp cV)))
 ·exact ((continuous_apply _).comp cV).comp (cF.comp cV)
def X6 (n : ℕ) (k : Fin (n+1))
  (p : QE n k) :
  SSet.toTop.{u}.obj (SSet.stdSimplex.{u}.obj (SimplexCategory.mk n) ⨯
   SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)) :=
 (SSet.toTop.{u}.map (QN.{u} n k))
  ((SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n+1))).symm (Xz k p))
lemma Q28 {n : ℕ} (k : Fin (n+1)) (hk : k.val+1< n+1)
  (p : _root_.stdSimplex ℝ (Fin (n+1))×uI)
  (hp1 : p∈QE n k) (hp2 : p∈QE n ⟨k.val+1,hk⟩) :
  X6.{u} n k ⟨p,hp1⟩=X6.{u} n ⟨k.val+1,hk⟩ ⟨p,hp2⟩:=by
 have heq_t : 1 - (p.2 : ℝ)=Qp p.1 k:=by
  have hle1 : 1 - (p.2 : ℝ)≤ Qp p.1 k:=hp1.2
  have hle2 : Qp p.1 k≤ 1 - (p.2 : ℝ):=by
   rw [XV p.1 k hk]
   exact hp2.1
  linarith
 let d : SimplexCategory.mk n ⟶ SimplexCategory.mk (n+1) :=
  SimplexCategory.δ ⟨k.val+1,by omega⟩
 have hval_d : ∀ i : Fin (n+1),(d.toOrderHom i).val=if i.val< k.val+1 then i.val else i.val+1:=by
  intro i
  change (Fin.succAbove ⟨k.val+1,by omega⟩ i).val=_
  unfold Fin.succAbove
  by_cases hi : i.val< k.val+1
  ·have hc : i.castSucc< ⟨k.val+1,by omega⟩:=hi
   simp [hc,hi]
  ·have hc : ¬ i.castSucc< ⟨k.val+1,by omega⟩:=hi
   simp [hc,hi]
 have hcoord1 : Xz k ⟨p,hp1⟩=_root_.stdSimplex.map (ConcreteCategory.hom d) p.1:=by
  apply sEx
  ext j
  rw [Ql]
  change Q9 k p j=∑ i : Fin (n+1),if d.toOrderHom i=j then p.1.1 i else 0
  unfold Q9
  split_ifs with h1 h2 h3
  ·rw [Finset.sum_eq_single (⟨j.val,Nat.lt_trans h1 k.isLt⟩ : Fin (n+1))]
   ·have : d.toOrderHom ⟨j.val,Nat.lt_trans h1 k.isLt⟩=j :=
     Fin.ext (by rw [hval_d];dsimp only;simp [Nat.lt_succ_of_lt h1])
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;dsimp only;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·rw [heq_t,XI]
   rw [Finset.sum_eq_single k]
   ·have : d.toOrderHom k=j:=Fin.ext (by rw [hval_d];simp [h2])
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·rw [heq_t,sub_self]
   symm
   apply Finset.sum_eq_zero
   intro i _
   have : d.toOrderHom i≠j:=by
    intro h
    have:=cA Fin.val h;rw [hval_d] at this;split_ifs at this <;> omega
   simp [this]
  ·have hj_sub : j.val - 1< n+1:=by have:=j.isLt;omega
   rw [Finset.sum_eq_single (⟨j.val - 1,hj_sub⟩ : Fin (n+1))]
   ·have : d.toOrderHom ⟨j.val - 1,hj_sub⟩=j:=by
     apply Fin.ext;rw [hval_d];dsimp only
     have : ¬ (j.val - 1< k.val+1):=by omega
     simp [this];omega
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;dsimp only;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
 have hcoord2 : Xz ⟨k.val+1,hk⟩ ⟨p,hp2⟩=_root_.stdSimplex.map (ConcreteCategory.hom d) p.1:=by
  apply sEx
  ext j
  rw [Ql]
  change Q9 ⟨k.val+1,hk⟩ p j =
   ∑ i : Fin (n+1),if d.toOrderHom i=j then p.1.1 i else 0
  have heq_lt : 1 - (p.2 : ℝ)=Qx p.1 ⟨k.val+1,hk⟩:=by
   rw [← XV p.1 k hk];exact heq_t
  unfold Q9
  split_ifs with h1 h2 h3
  ·dsimp only at h1
   have hj_lt : j.val< n+1:=Nat.lt_trans h1 hk
   rw [Finset.sum_eq_single (⟨j.val,hj_lt⟩ : Fin (n+1))]
   ·have : d.toOrderHom ⟨j.val,hj_lt⟩=j:=Fin.ext (by rw [hval_d];dsimp only;simp [h1])
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;dsimp only;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·dsimp only at h1 h2
   rw [heq_lt,sub_self]
   symm
   apply Finset.sum_eq_zero
   intro i _
   have : d.toOrderHom i≠j:=by
    intro h
    have:=cA Fin.val h;rw [hval_d] at this;split_ifs at this <;> omega
   simp [this]
  ·dsimp only at h1 h2 h3
   rw [heq_lt,XI]
   rw [Finset.sum_eq_single ⟨k.val+1,hk⟩]
   ·have : d.toOrderHom ⟨k.val+1,hk⟩=j:=Fin.ext (by rw [hval_d];dsimp only;simp [h3])
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;dsimp only;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·dsimp only at h1 h2 h3
   have hj_sub : j.val - 1< n+1:=by have:=j.isLt;omega
   rw [Finset.sum_eq_single (⟨j.val - 1,hj_sub⟩ : Fin (n+1))]
   ·have : d.toOrderHom ⟨j.val - 1,hj_sub⟩=j:=by
     apply Fin.ext;rw [hval_d];dsimp only
     have : ¬ (j.val - 1< k.val+1):=by omega
     simp [this];omega
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=by
     intro h;apply hi;apply Fin.ext
     have:=cA Fin.val h;rw [hval_d] at this;dsimp only;split_ifs at this <;> omega
    simp [this]
   ·intro h;exact (h (fMU _)).elim
 have hshuf : SSet.stdSimplex.{u}.map d ≫ QN.{u} n k =
   SSet.stdSimplex.{u}.map d ≫ QN.{u} n ⟨k.val+1,hk⟩:=by
  apply prod.hom_ext
  ·simp only [QN,Category.assoc,prod.lift_fst]
   rw [← SSet.stdSimplex.{u}.map_comp,← SSet.stdSimplex.{u}.map_comp]
   congr 1
   have h1 : d ≫ Zm n k=𝟙 _:=SimplexCategory.δ_comp_σ_succ (i:=k)
   have h2 : d ≫ Zm n ⟨k.val+1,hk⟩=𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i:=⟨k.val+1,hk⟩)
   exact h1.trans h2.symm
  ·simp only [QN,Category.assoc,prod.lift_snd]
   rw [← SSet.stdSimplex.{u}.map_comp,← SSet.stdSimplex.{u}.map_comp]
   congr 1
   apply SimplexCategory.Hom.ext
   ext i
   have hne : (Fin.succAbove (⟨k.val+1,by omega⟩ : Fin (n+2)) i).val≠k.val+1 :=
    fun h=>Fin.succAbove_ne (⟨k.val+1,by omega⟩ : Fin (n+2)) i (Fin.ext h)
   change (if (Fin.succAbove (⟨k.val+1,by omega⟩ : Fin (n+2)) i).val≤ k.val then (0 : Fin 2) else 1).val =
    (if (Fin.succAbove (⟨k.val+1,by omega⟩ : Fin (n+2)) i).val≤ k.val+1 then (0 : Fin 2) else 1).val
   split_ifs with h1 h2 h2
   ·rfl
   ·omega
   ·omega
   ·rfl
 unfold X6
 rw [hcoord1,hcoord2]
 have hnat:=SimplexCategory.toTopHomeo_symm_naturality_apply.{u} d p.1
 rw [hnat]
 change (SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map d) ≫ SSet.toTop.{u}.map (QN.{u} n k))
   ((SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk n)).symm p.1) =
  (SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map d) ≫ SSet.toTop.{u}.map (QN.{u} n ⟨k.val+1,hk⟩))
   ((SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk n)).symm p.1)
 rw [← SSet.toTop.{u}.map_comp,← SSet.toTop.{u}.map_comp,hshuf]
lemma Q32 {n : ℕ} {k m : Fin (n+1)}
  (p : _root_.stdSimplex ℝ (Fin (n+1))×uI)
  (hpk : p∈QE n k) (hpm : p∈QE n m) :
  X6.{u} n k ⟨p,hpk⟩=X6.{u} n m ⟨p,hpm⟩:=by
 suffices hle : ∀ (a b : Fin (n+1)),a≤ b →
   ∀ (ha : p∈QE n a) (hb : p∈QE n b),
   X6.{u} n a ⟨p,ha⟩=X6.{u} n b ⟨p,hb⟩ by
  rcases le_total k m with h | h
  ·exact hle k m h hpk hpm
  ·exact (hle m k h hpm hpk).symm
 intro a b hab
 have hnat : ∀ (d : ℕ) (a b : Fin (n+1)),b.val=a.val+d →
   ∀ (ha : p∈QE n a) (hb : p∈QE n b),
   X6.{u} n a ⟨p,ha⟩=X6.{u} n b ⟨p,hb⟩:=by
  intro d
  induction d with
  | zero =>
   intro a b h ha hb
   have hab' : a=b:=Fin.ext (by omega)
   subst hab'
   rfl
  | succ d ih =>
   intro a b h ha hb
   have ha1 : a.val+1< n+1:=by omega
   let a' : Fin (n+1):=⟨a.val+1,ha1⟩
   have ha'_mem : p∈QE n a':=by
    constructor
    ·rw [← XV p.1 a ha1]
     have hlt : a< b:=by show a.val< b.val;omega
     exact (Q1r p.1 hlt).trans hb.1
    ·exact ha.2.trans (Q3q p.1 (by show a.val≤ a.val+1;omega))
   exact (Q28.{u} a ha1 p ha ha'_mem).trans
    (ih a' b (by show b.val=(a.val+1)+d;omega) ha'_mem hb)
 exact hnat (b.val - a.val) a b (by omega)
def Zz (n : SimplexCategory) :
  C(_root_.stdSimplex ℝ (Fin (n.len+1))×uI,
   SSet.toTop.{u}.obj (SSet.stdSimplex.{u}.obj n ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))):=by
 let f : _root_.stdSimplex ℝ (Fin (n.len+1))×uI →
   SSet.toTop.{u}.obj (SSet.stdSimplex.{u}.obj n ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)) :=
  fun p=>X6.{u} n.len (XU p).choose
   ⟨p,(XU p).choose_spec⟩
 have hf_eq : ∀ (k : Fin (n.len+1)) (p : _root_.stdSimplex ℝ (Fin (n.len+1))×uI)
   (hp : p∈QE n.len k),f p=X6.{u} n.len k ⟨p,hp⟩:=by
  intro k p hp
  exact Q32.{u} p _ hp
 have hf_cont : Continuous f:=by
  rw [continuous_iff_isClosed]
  intro C hC
  have hcov : f ⁻¹' C=⋃ k : Fin (n.len+1),(f ⁻¹' C∩QE n.len k):=by
   ext p
   simp only [sIU,sIn]
   constructor
   ·intro hp
    obtain ⟨k,hk⟩:=XU p
    exact ⟨k,hp,hk⟩
   ·rintro ⟨k,hp,_⟩
    exact hp
  rw [hcov]
  refine isClosed_iUnion_of_finite fun k=>?_
  have hpiece_cont : Continuous (X6.{u} n.len k) :=
   ((SSet.toTop.{u}.map (QN.{u} n.len k)).hom.continuous.comp
    (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n.len+1))).symm.continuous).comp
    (Q1t n.len k)
  have hsub_closed : IsClosed ((X6.{u} n.len k) ⁻¹' C):=hC.preimage hpiece_cont
  have hclosed_img : IsClosed ((Subtype.val : QE n.len k→ _) ''
    ((X6.{u} n.len k) ⁻¹' C)) :=
   (Q2f n.len k).isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed
  convert hclosed_img using 1
  ext p
  simp only [sIn,sPe,sIm,Subtype.exists]
  constructor
  ·rintro ⟨hpC,hpk⟩
   refine ⟨p,hpk,?_,rfl⟩
   rw [← hf_eq k p hpk]
   exact hpC
  ·rintro ⟨q,hqk,hqC,rfl⟩
   refine ⟨?_,hqk⟩
   rw [hf_eq k q hqk]
   exact hqC
 exact ⟨f,hf_cont⟩
lemma Zu (n : SimplexCategory) (k : Fin (n.len+1))
  (p : _root_.stdSimplex ℝ (Fin (n.len+1))×uI) (hp : p∈QE n.len k) :
  Zz.{u} n p=X6.{u} n.len k ⟨p,hp⟩ :=
 Q32.{u} p _ hp
lemma Q4d (n : SimplexCategory) (u : _root_.stdSimplex ℝ (Fin (n.len+1))) :
  Zz.{u} n (u,0) =
   (SSet.toTop.{u}.map (Qr (SSet.stdSimplex.{u}.obj n) 0))
    ((SimplexCategory.toTopHomeo.{u} n).symm u):=by
 have hp : (u,(0 : uI))∈QE n.len (Fin.last n.len):=by
  constructor
  ·have : Qx u (Fin.last n.len)≤ Qp u (Fin.last n.len) :=
    Q3l u _
   rw [Zh] at this
   simpa using this
  ·rw [Zh];simp
 rw [Zu.{u} n (Fin.last n.len) (u,0) hp]
 let d : n ⟶ SimplexCategory.mk (n.len+1) :=
  SimplexCategory.δ (Fin.last (n.len+1))
 have hcoord : Xz (Fin.last n.len) ⟨(u,0),hp⟩ =
   _root_.stdSimplex.map (ConcreteCategory.hom d) u:=by
  apply sEx
  ext j
  rw [Ql]
  change Q9 (Fin.last n.len) (u,0) j =
   ∑ i : Fin (n.len+1),if d.toOrderHom i=j then u.1 i else 0
  have hval_d : ∀ i : Fin (n.len+1),(d.toOrderHom i).val=i.val:=by
   intro i
   change (Fin.succAbove (Fin.last (n.len+1)) i).val=i.val
   simp [Fin.succAbove_last]
  unfold Q9
  split_ifs with h1 h2 h3
  ·rw [Finset.sum_eq_single ⟨j.val,by omega⟩]
   ·have : d.toOrderHom ⟨j.val,by omega⟩=j:=Fin.ext (by rw [hval_d])
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=fun h=>hi (Fin.ext (by have:=cA Fin.val h;rwa [hval_d] at this))
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·have hsub : (1 - ((0 : uI) : ℝ)) - Qx u (Fin.last n.len) =
     u.1 (Fin.last n.len):=by
    have:=XI u (Fin.last n.len)
    rw [Zh] at this
    simpa using this
   rw [hsub]
   rw [Finset.sum_eq_single (Fin.last n.len)]
   ·have : d.toOrderHom (Fin.last n.len)=j:=Fin.ext (by rw [hval_d];exact h2.symm)
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=fun h=>hi (Fin.ext (by have:=cA Fin.val h;rw [hval_d] at this;exact this.trans h2))
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·rw [Zh]
   simp only [Set.Icc.coe_zero,sub_zero,sub_self]
   symm
   apply Finset.sum_eq_zero
   intro i _
   have : d.toOrderHom i≠j:=fun h=>by
    have:=cA Fin.val h;rw [hval_d] at this;have:=i.isLt;simp only [Fin.val_last] at h3;omega
   simp [this]
  ·exfalso;have:=j.isLt;simp only [Fin.val_last] at h1 h2 h3;omega
 have hshuf : SSet.stdSimplex.{u}.map d ≫ QN.{u} n.len (Fin.last n.len) =
   Qr (SSet.stdSimplex.{u}.obj n) 0:=by
  apply prod.hom_ext
  ·simp only [QN,Qr,Category.assoc,prod.lift_fst]
   rw [← SSet.stdSimplex.{u}.map_comp]
   have hd : d ≫ Zm n.len (Fin.last n.len)=𝟙 n :=
    SimplexCategory.δ_comp_σ_succ (i:=Fin.last n.len)
   rw [hd,SSet.stdSimplex.{u}.map_id]
  ·simp only [QN,Qr,Category.assoc,prod.lift_snd]
   rw [← SSet.stdSimplex.{u}.map_comp]
   ext m x
   apply SSet.stdSimplex.objEquiv.injective
   apply SimplexCategory.Hom.ext
   ext i
   change ((d ≫ Q0s n.len (Fin.last n.len)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)).val =
    (0 : Fin 2).val
   have hval : (d.toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)).val≤ n.len:=by
    change (Fin.succAbove (Fin.last (n.len+1)) _).val≤ n.len
    simp only [Fin.succAbove_last,Fin.val_castSucc]
    exact Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv x).toOrderHom i).isLt
   change (if (d.toOrderHom _).val≤ (Fin.last n.len).val then (0 : Fin 2) else 1).val=0
   simp [hval]
 unfold X6
 rw [hcoord]
 have hnat:=SimplexCategory.toTopHomeo_symm_naturality_apply.{u} d u
 rw [hnat]
 change (SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map d) ≫
   SSet.toTop.{u}.map (QN.{u} n.len (Fin.last n.len)))
   ((SimplexCategory.toTopHomeo.{u} n).symm u)=_
 rw [← SSet.toTop.{u}.map_comp,hshuf]
lemma Q4s (n : SimplexCategory) (u : _root_.stdSimplex ℝ (Fin (n.len+1))) :
  Zz.{u} n (u,1) =
   (SSet.toTop.{u}.map (Qr (SSet.stdSimplex.{u}.obj n) 1))
    ((SimplexCategory.toTopHomeo.{u} n).symm u):=by
 have hp : (u,(1 : uI))∈QE n.len 0:=by
  constructor
  ·rw [ZF];simp
  ·simp only [Set.Icc.coe_one,sub_self,Qp]
   exact Finset.sum_nonneg fun i _=>by split_ifs <;> [exact u.2.1 i;exact le_rfl]
 rw [Zu.{u} n 0 (u,1) hp]
 let d : n ⟶ SimplexCategory.mk (n.len+1) :=
  SimplexCategory.δ (0 : Fin (n.len+2))
 have hcoord : Xz 0 ⟨(u,1),hp⟩ =
   _root_.stdSimplex.map (ConcreteCategory.hom d) u:=by
  apply sEx
  ext j
  rw [Ql]
  change Q9 0 (u,1) j =
   ∑ i : Fin (n.len+1),if d.toOrderHom i=j then u.1 i else 0
  have hval_d : ∀ i : Fin (n.len+1),(d.toOrderHom i).val=i.val+1:=by
   intro i
   change (Fin.succAbove 0 i).val=i.val+1
   simp
  unfold Q9
  split_ifs with h1 h2 h3
  ·exfalso;simp at h1
  ·rw [ZF]
   simp only [Set.Icc.coe_one,sub_self]
   symm
   apply Finset.sum_eq_zero
   intro i _
   have : d.toOrderHom i≠j:=fun h=>by
    have:=cA Fin.val h;rw [hval_d] at this;simp only [Fin.val_zero] at h2;omega
   simp [this]
  ·have hsub : Qp u 0 - (1 - ((1 : uI) : ℝ))=u.1 0:=by
    have:=XI u 0
    rw [ZF] at this
    simpa using this
   rw [hsub]
   rw [Finset.sum_eq_single 0]
   ·have : d.toOrderHom 0=j:=Fin.ext (by rw [hval_d];simp only [Fin.val_zero] at h3 ⊢;omega)
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=fun h=>hi (Fin.ext (by have:=cA Fin.val h;rw [hval_d] at this;simp only [Fin.val_zero] at h3 ⊢;omega))
    simp [this]
   ·intro h;exact (h (fMU _)).elim
  ·have hj_sub : j.val - 1< n.len+1:=by have:=j.isLt;omega
   rw [Finset.sum_eq_single (⟨j.val - 1,hj_sub⟩ : Fin (n.len+1))]
   ·have : d.toOrderHom ⟨j.val - 1,hj_sub⟩=j:=Fin.ext (by rw [hval_d];dsimp only;simp only [Fin.val_zero] at h2 h3;omega)
    simp [this]
   ·intro i _ hi
    have : d.toOrderHom i≠j:=fun h=>hi (Fin.ext (by have:=cA Fin.val h;rw [hval_d] at this;dsimp only;simp only [Fin.val_zero] at h2 h3;omega))
    simp [this]
   ·intro h;exact (h (fMU _)).elim
 have hshuf : SSet.stdSimplex.{u}.map d ≫ QN.{u} n.len 0 =
   Qr (SSet.stdSimplex.{u}.obj n) 1:=by
  apply prod.hom_ext
  ·simp only [QN,Qr,Category.assoc,prod.lift_fst]
   rw [← SSet.stdSimplex.{u}.map_comp]
   have hd : d ≫ Zm n.len 0=𝟙 n:=SimplexCategory.δ_comp_σ_self (i:=0)
   rw [hd,SSet.stdSimplex.{u}.map_id]
  ·simp only [QN,Qr,Category.assoc,prod.lift_snd]
   rw [← SSet.stdSimplex.{u}.map_comp]
   ext m x
   apply SSet.stdSimplex.objEquiv.injective
   apply SimplexCategory.Hom.ext
   ext i
   change (if (Fin.succAbove (0 : Fin (n.len+2)) ((SSet.stdSimplex.objEquiv x).toOrderHom i)).val≤ 0
     then (0 : Fin 2) else 1).val=(1 : Fin 2).val
   simp
 unfold X6
 rw [hcoord]
 have hnat:=SimplexCategory.toTopHomeo_symm_naturality_apply.{u} d u
 rw [hnat]
 change (SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map d) ≫ SSet.toTop.{u}.map (QN.{u} n.len 0))
   ((SimplexCategory.toTopHomeo.{u} n).symm u)=_
 rw [← SSet.toTop.{u}.map_comp,hshuf]
lemma Q08 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
  (P : B→ Prop) [DecidablePred P] (f : A→ B) (v : A→ ℝ) :
  (∑ j : B,if P j then ∑ i : A,if f i=j then v i else 0 else 0) =
   ∑ i : A,if P (f i) then v i else 0:=by
 have h1 : ∀ j : B,
   (if P j then ∑ i : A,if f i=j then v i else 0 else 0) =
    ∑ i : A,if P j then (if f i=j then v i else 0) else 0:=by
  intro j;split_ifs <;> simp
 simp_rw [h1]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [Finset.sum_eq_single (f i)]
 ·simp
 ·intro j _ hj;simp [Ne.symm hj]
 ·intro h;exact (h (fMU _)).elim
lemma QO {a b c : ℕ} (h1 : ¬ a≤ b) (h2 : a< c+1) : a - 1< c:=by omega
def Qf {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len+1)) :
  SimplexCategory.mk (m.len+1) ⟶ SimplexCategory.mk (n.len+1) :=
 SimplexCategory.Hom.mk
  ⟨fun j =>
   if h : j.val≤ r.val then
    ⟨(α.toOrderHom ⟨j.val,Nat.lt_of_le_of_lt h r.isLt⟩).val,
     Nat.lt_succ_of_lt (α.toOrderHom ⟨j.val,Nat.lt_of_le_of_lt h r.isLt⟩).isLt⟩
   else
    ⟨(α.toOrderHom ⟨j.val - 1,QO h j.isLt⟩).val+1,
     Nat.succ_lt_succ (α.toOrderHom ⟨j.val - 1,QO h j.isLt⟩).isLt⟩,by
   intro a b hab
   have hab_val : a.val≤ b.val:=hab
   have hr_lt:=r.isLt
   have ha_lt : a.val< m.len+2:=a.isLt
   have hb_lt : b.val< m.len+2:=b.isLt
   dsimp only
   split_ifs with ha hb hb
   ·exact α.toOrderHom.monotone (show (⟨a.val,Nat.lt_of_le_of_lt ha hr_lt⟩ : Fin (m.len+1))≤ ⟨b.val,Nat.lt_of_le_of_lt hb hr_lt⟩ from hab_val)
   ·have h1 : (α.toOrderHom ⟨a.val,Nat.lt_of_le_of_lt ha hr_lt⟩).val ≤
      (α.toOrderHom ⟨b.val - 1,QO hb hb_lt⟩).val :=
     α.toOrderHom.monotone (show a.val≤ b.val - 1 by omega)
    change (α.toOrderHom _).val≤ (α.toOrderHom _).val+1
    omega
   ·omega
   ·have h1 : (α.toOrderHom ⟨a.val - 1,QO ha ha_lt⟩).val ≤
      (α.toOrderHom ⟨b.val - 1,QO hb hb_lt⟩).val :=
     α.toOrderHom.monotone (show a.val - 1≤ b.val - 1 by omega)
    change (α.toOrderHom _).val+1≤ (α.toOrderHom _).val+1
    omega⟩
lemma XF {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len+1))
  (j : Fin (m.len+2)) :
  ((Qf α r).toOrderHom j).val =
   if h : j.val≤ r.val then (α.toOrderHom ⟨j.val,Nat.lt_of_le_of_lt h r.isLt⟩).val
   else (α.toOrderHom ⟨j.val - 1,QO h j.isLt⟩).val+1:=by
 change (if h : j.val≤ r.val then (⟨(α.toOrderHom _).val,_⟩ : Fin (n.len+2))
     else ⟨(α.toOrderHom _).val+1,_⟩).val=_
 split_ifs <;> rfl
lemma Q1i {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len+1)) :
  SSet.stdSimplex.{u}.map (Qf α r) ≫ QN.{u} n.len (α.toOrderHom r) =
   QN.{u} m.len r ≫ prod.map (SSet.stdSimplex.{u}.map α) (𝟙 _):=by
 let k : Fin (n.len+1):=α.toOrderHom r
 have hσ : ∀ {q : ℕ} (c : Fin (q+1)) (x : Fin (q+2)),
   ((SimplexCategory.σ c).toOrderHom x).val=if x.val≤ c.val then x.val else x.val - 1:=by
  intro q c x
  change (Fin.predAbove c x).val=_
  unfold Fin.predAbove
  by_cases h : x.val≤ c.val
  ·have hnc : ¬ c.castSucc< x:=by show ¬ c.val< x.val;omega
   simp [hnc,h]
  ·have hc : c.castSucc< x:=by show c.val< x.val;omega
   simp [hc,h]
 apply prod.hom_ext
 ·simp only [QN,Category.assoc,prod.lift_fst,prod.map_fst]
  rw [prod.lift_fst_assoc]
  change SSet.stdSimplex.{u}.map (Qf α r) ≫ SSet.stdSimplex.{u}.map (Zm n.len k) =
   SSet.stdSimplex.{u}.map (Zm m.len r) ≫ SSet.stdSimplex.{u}.map α
  rw [← SSet.stdSimplex.{u}.map_comp,← SSet.stdSimplex.{u}.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  ext j
  change ((SimplexCategory.σ k).toOrderHom ((Qf α r).toOrderHom j)).val =
   (α.toOrderHom ((SimplexCategory.σ r).toOrderHom j)).val
  rw [hσ k,XF α r j]
  by_cases h1 : j.val≤ r.val
  ·have hmono : (α.toOrderHom ⟨j.val,Nat.lt_of_le_of_lt h1 r.isLt⟩).val≤ k.val :=
    α.toOrderHom.monotone (show (⟨j.val,_⟩ : Fin (m.len+1))≤ r from h1)
   simp only [h1,dite_true,hmono,ite_true]
   congr 2
   apply Fin.ext
   rw [hσ r]
   simp [h1]
  ·have hj_lt : j.val< m.len+2:=j.isLt
   have hmono : k.val≤ (α.toOrderHom ⟨j.val - 1,QO h1 hj_lt⟩).val :=
    α.toOrderHom.monotone (show r≤ ⟨j.val - 1,QO h1 hj_lt⟩ by change r.val≤ j.val - 1;omega)
   have hnot : ¬ (α.toOrderHom ⟨j.val - 1,QO h1 hj_lt⟩).val+1≤ k.val:=by omega
   simp only [h1,dite_false,hnot,ite_false,Nat.add_sub_cancel]
   congr 2
   apply Fin.ext
   rw [hσ r]
   simp [h1]
 ·simp only [QN,Category.assoc,prod.lift_snd,prod.map_snd,Category.comp_id]
  change SSet.stdSimplex.{u}.map (Qf α r) ≫ SSet.stdSimplex.{u}.map (Q0s n.len k) =
   SSet.stdSimplex.{u}.map (Q0s m.len r)
  rw [← SSet.stdSimplex.{u}.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  ext j
  change (if ((Qf α r).toOrderHom j).val≤ k.val then (0 : Fin 2) else 1).val =
     (if j.val≤ r.val then (0 : Fin 2) else 1).val
  rw [XF α r j]
  by_cases h1 : j.val≤ r.val
  ·have hmono : (α.toOrderHom ⟨j.val,Nat.lt_of_le_of_lt h1 r.isLt⟩).val≤ k.val :=
    α.toOrderHom.monotone (show (⟨j.val,_⟩ : Fin (m.len+1))≤ r from h1)
   simp [h1,hmono]
  ·have hj_lt : j.val< m.len+2:=j.isLt
   have hmono : k.val≤ (α.toOrderHom ⟨j.val - 1,QO h1 hj_lt⟩).val :=
    α.toOrderHom.monotone (show r≤ ⟨j.val - 1,QO h1 hj_lt⟩ by change r.val≤ j.val - 1;omega)
   have hnot : ¬ (α.toOrderHom ⟨j.val - 1,QO h1 hj_lt⟩).val+1≤ k.val:=by omega
   simp [h1,hnot]
lemma Zs {m : ℕ} (r : Fin (m+1)) (F : Fin (m+2)→ ℝ) :
  ∑ j : Fin (m+2),F j =
   F ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩+F ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩ +
    (∑ i : Fin (m+1),if _ : i.val< r.val then F ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0) +
    (∑ i : Fin (m+1),if _ : r.val< i.val then F ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0):=by
 let r0 : Fin (m+2):=⟨r.val,Nat.lt_succ_of_lt r.isLt⟩
 let r1 : Fin (m+2):=⟨r.val+1,Nat.succ_lt_succ r.isLt⟩
 have hr0_val : r0.val=r.val:=rfl
 have hr1_val : r1.val=r.val+1:=rfl
 have hr01 : r0≠r1:=fun h=>by
  have:=cA Fin.val h;rw [hr0_val,hr1_val] at this;omega
 rw [← Finset.add_sum_erase _ _ (fMU r0)]
 have hr1_mem : r1∈Finset.univ.erase r0 :=
  Finset.mem_erase.mpr ⟨hr01.symm,fMU r1⟩
 rw [← Finset.add_sum_erase _ _ hr1_mem,add_assoc]
 let S:=(Finset.univ.erase r0).erase r1
 have hpart :
   ∑ j∈S,F j =
    (∑ j∈S.filter (fun j=>j.val< r.val),F j) +
    (∑ j∈S.filter (fun j=>¬ j.val< r.val),F j) :=
  (Finset.sum_filter_add_sum_filter_not S (fun j=>j.val< r.val) F).symm
 have hlt_eq :
   ∑ j∈S.filter (fun j=>j.val< r.val),F j =
    ∑ i : Fin (m+1),if hlt : i.val< r.val then F ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0:=by
  have hfilt : (∑ i : Fin (m+1),if hlt : i.val< r.val then F ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0) =
    ∑ i∈Finset.univ.filter (fun i : Fin (m+1)=>i.val< r.val),F ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩:=by
   rw [Finset.sum_filter]
   refine Finset.sum_congr rfl fun i _=>?_
   split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun j hj=>(⟨j.val,Nat.lt_trans (fMF.mp hj).2 r.isLt⟩ : Fin (m+1)))
   ?_ ?_ ?_ ?_
  ·intro j hj
   exact fMF.mpr ⟨fMU _,(fMF.mp hj).2⟩
  ·intro a _ b _ h
   exact Fin.ext (cA (Fin.val (n:=m+1)) h)
  ·intro i hi
   have hlt:=(fMF.mp hi).2
   refine ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,?_,rfl⟩
   refine fMF.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,fMU _⟩⟩,hlt⟩
   ·intro h;have:=cA Fin.val h;rw [hr1_val] at this;dsimp only at this;omega
   ·intro h;have:=cA Fin.val h;rw [hr0_val] at this;dsimp only at this;omega
  ·intro _ _;rfl
 have hgt_eq :
   ∑ j∈S.filter (fun j=>¬ j.val< r.val),F j =
    ∑ i : Fin (m+1),if hgt : r.val< i.val then F ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0:=by
  have hfilt : (∑ i : Fin (m+1),if hgt : r.val< i.val then F ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0) =
    ∑ i∈Finset.univ.filter (fun i : Fin (m+1)=>r.val< i.val),F ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:=by
   rw [Finset.sum_filter]
   refine Finset.sum_congr rfl fun i _=>?_
   split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun j hj=>(⟨j.val - 1,by
    have hmem:=(fMF.mp hj).1
    have hne1 : j.val≠r.val+1:=fun h=>(Finset.mem_erase.mp hmem).1 (Fin.ext (by rw [hr1_val];exact h))
    have hne0 : j.val≠r.val:=fun h=>(Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 (Fin.ext (by rw [hr0_val];exact h))
    have hge:=(fMF.mp hj).2
    have hjlt:=j.isLt
    omega⟩ : Fin (m+1))) ?_ ?_ ?_ ?_
  ·intro j hj
   have hmem:=(fMF.mp hj).1
   have hne1 : j.val≠r.val+1:=fun h=>(Finset.mem_erase.mp hmem).1 (Fin.ext (by rw [hr1_val];exact h))
   have hne0 : j.val≠r.val:=fun h=>(Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 (Fin.ext (by rw [hr0_val];exact h))
   have hge:=(fMF.mp hj).2
   exact fMF.mpr ⟨fMU _,by show r.val< j.val - 1;omega⟩
  ·intro a ha b hb h
   have ha1 : a.val≠r.val+1:=fun e=>(Finset.mem_erase.mp (fMF.mp ha).1).1 (Fin.ext (by rw [hr1_val];exact e))
   have ha0 : a.val≠r.val:=fun e=>(Finset.mem_erase.mp (Finset.mem_erase.mp (fMF.mp ha).1).2).1 (Fin.ext (by rw [hr0_val];exact e))
   have hage:=(fMF.mp ha).2
   have hb1 : b.val≠r.val+1:=fun e=>(Finset.mem_erase.mp (fMF.mp hb).1).1 (Fin.ext (by rw [hr1_val];exact e))
   have hb0 : b.val≠r.val:=fun e=>(Finset.mem_erase.mp (Finset.mem_erase.mp (fMF.mp hb).1).2).1 (Fin.ext (by rw [hr0_val];exact e))
   have hbge:=(fMF.mp hb).2
   have hv:=cA (Fin.val (n:=m+1)) h
   dsimp only at hv
   exact Fin.ext (by omega)
  ·intro i hi
   have hgt:=(fMF.mp hi).2
   refine ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,?_,Fin.ext (by simp)⟩
   refine fMF.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,fMU _⟩⟩,by show ¬ i.val+1< r.val;omega⟩
   ·intro h;have:=cA Fin.val h;rw [hr1_val] at this;dsimp only at this;omega
   ·intro h;have:=cA Fin.val h;rw [hr0_val] at this;dsimp only at this;omega
  ·intro j hj
   have hmem:=(fMF.mp hj).1
   have hne1 : j.val≠r.val+1:=fun h=>(Finset.mem_erase.mp hmem).1 (Fin.ext (by rw [hr1_val];exact h))
   have hne0 : j.val≠r.val:=fun h=>(Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 (Fin.ext (by rw [hr0_val];exact h))
   have hge:=(fMF.mp hj).2
   congr 1
   exact Fin.ext (by dsimp only;omega)
 linarith [hpart,hlt_eq,hgt_eq]
lemma Zq {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len+1)) :
  ((Qf α r).toOrderHom ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩).val=(α.toOrderHom r).val:=by
 rw [XF];simp
lemma Zr {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len+1)) :
  ((Qf α r).toOrderHom ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩).val=(α.toOrderHom r).val+1:=by
 rw [XF]
 have hnot : ¬ r.val+1≤ r.val:=by omega
 simp only [hnot,dite_false]
 congr 1
lemma XN {m n : SimplexCategory} (α : m ⟶ n) (r i : Fin (m.len+1))
  (hlt : i.val< r.val) :
  ((Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩).val=(α.toOrderHom i).val:=by
 rw [XF]
 have hle : i.val≤ r.val:=le_of_lt hlt
 simp [hle]
lemma XM {m n : SimplexCategory} (α : m ⟶ n) (r i : Fin (m.len+1))
  (hgt : r.val< i.val) :
  ((Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩).val=(α.toOrderHom i).val+1:=by
 rw [XF]
 have hnot : ¬ i.val+1≤ r.val:=by omega
 simp only [hnot,dite_false]
 congr 1
lemma Q39 {m : ℕ} (r : Fin (m+1))
  (v : _root_.stdSimplex ℝ (Fin (m+1))) (t : uI) :
  Q9 r (v,t) ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩=(1 - (t : ℝ)) - Qx v r:=by
 unfold Q9;simp
lemma Q38 {m : ℕ} (r : Fin (m+1))
  (v : _root_.stdSimplex ℝ (Fin (m+1))) (t : uI) :
  Q9 r (v,t) ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩=Qp v r - (1 - (t : ℝ)):=by
 unfold Q9
 have ha : ¬ r.val+1< r.val:=by omega
 simp [ha]
lemma Q0y {m : ℕ} (r i : Fin (m+1)) (hlt : i.val< r.val)
  (v : _root_.stdSimplex ℝ (Fin (m+1))) (t : uI) :
  Q9 r (v,t) ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=v.1 i:=by
 unfold Q9;simp [hlt]
lemma Q0z {m : ℕ} (r i : Fin (m+1)) (hgt : r.val< i.val)
  (v : _root_.stdSimplex ℝ (Fin (m+1))) (t : uI) :
  Q9 r (v,t) ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=v.1 i:=by
 unfold Q9
 have h1 : ¬ i.val+1< r.val:=by omega
 have h2 : ¬ i.val+1=r.val:=by omega
 have h3 : ¬ i.val=r.val:=by omega
 simp [h1,h2,h3]
lemma Q3d {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI)
  (r : Fin (m.len+1)) (c : Fin (n.len+2)) (hc : c.val< (α.toOrderHom r).val) :
  (∑ j : Fin (m.len+2),if (Qf α r).toOrderHom j=c then Q9 r (v,t) j else 0) =
   (_root_.stdSimplex.map (ConcreteCategory.hom α) v).1 ⟨c.val,Nat.lt_trans hc (α.toOrderHom r).isLt⟩:=by
 rw [Zs r]
 have hr0 : (Qf α r).toOrderHom ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zq] at this;omega
 have hr1 : (Qf α r).toOrderHom ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zr] at this;omega
 have hgt0 : (∑ i : Fin (m.len+1),if hgt : r.val< i.val then
   (if (Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0) else 0)=0:=by
  apply Finset.sum_eq_zero;intro i _
  split_ifs with hgt heq
  ·exfalso;have:=cA Fin.val heq;rw [XM α r i hgt] at this
   have : (α.toOrderHom r).val≤ (α.toOrderHom i).val:=α.toOrderHom.monotone (le_of_lt hgt)
   omega
  ·rfl
  ·rfl
 simp only [hr0,hr1,ite_false,zero_add,hgt0,add_zero]
 rw [Ql]
 refine Finset.sum_congr rfl fun i _=>?_
 change _=if α.toOrderHom i=⟨c.val,Nat.lt_trans hc (α.toOrderHom r).isLt⟩ then v.1 i else 0
 by_cases hlt : i.val< r.val
 ·simp only [hlt,dite_true,Q0y r i hlt v t]
  have hiff : ((Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=c) ↔
    (α.toOrderHom i=⟨c.val,Nat.lt_trans hc (α.toOrderHom r).isLt⟩):=by
   constructor
   ·intro h;apply Fin.ext;have:=cA Fin.val h;rwa [XN α r i hlt] at this
   ·intro h;apply Fin.ext;rw [XN α r i hlt];exact cA Fin.val h
  simp [hiff]
 ·simp only [hlt,dite_false]
  have hne : α.toOrderHom i≠⟨c.val,Nat.lt_trans hc (α.toOrderHom r).isLt⟩:=fun h=>by
   have hval : (α.toOrderHom i).val=c.val:=cA Fin.val h
   have hmono : (α.toOrderHom r).val≤ (α.toOrderHom i).val:=α.toOrderHom.monotone (by show r.val≤ i.val;omega)
   omega
  simp [hne]
lemma Q3m {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI)
  (r : Fin (m.len+1)) (c : Fin (n.len+2)) (hc : c.val=(α.toOrderHom r).val) :
  (∑ j : Fin (m.len+2),if (Qf α r).toOrderHom j=c then Q9 r (v,t) j else 0) =
   (1 - (t : ℝ)) - Qx (_root_.stdSimplex.map (ConcreteCategory.hom α) v) (α.toOrderHom r):=by
 let k:=α.toOrderHom r
 rw [Zs r]
 have hr0 : (Qf α r).toOrderHom ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩=c :=
  Fin.ext ((Zq α r).trans hc.symm)
 have hr1 : (Qf α r).toOrderHom ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zr] at this;omega
 have hgt0 : (∑ i : Fin (m.len+1),if hgt : r.val< i.val then
   (if (Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0) else 0)=0:=by
  apply Finset.sum_eq_zero;intro i _
  split_ifs with hgt heq
  ·exfalso;have:=cA Fin.val heq;rw [XM α r i hgt] at this
   have : k.val≤ (α.toOrderHom i).val:=α.toOrderHom.monotone (le_of_lt hgt)
   omega
  ·rfl
  ·rfl
 have hlt_eq : (∑ i : Fin (m.len+1),if hlt : i.val< r.val then
   (if (Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0) else 0) =
   ∑ i : Fin (m.len+1),if i.val< r.val∧(α.toOrderHom i).val=k.val then v.1 i else 0:=by
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hlt : i.val< r.val
  ·simp only [hlt,dite_true,Q0y r i hlt v t,true_and]
   have hiff : ((Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=c) ↔
     (α.toOrderHom i).val=k.val:=by
    constructor
    ·intro h;have:=cA Fin.val h;rw [XN α r i hlt] at this;omega
    ·intro h;apply Fin.ext;rw [XN α r i hlt];omega
   simp [hiff]
  ·simp [hlt]
 simp only [hr0,hr1,ite_true,ite_false,add_zero,hgt0,Q39,hlt_eq]
 have hsum_lt_k : Qx (_root_.stdSimplex.map (ConcreteCategory.hom α) v) k =
   ∑ i : Fin (m.len+1),if (α.toOrderHom i).val< k.val then v.1 i else 0:=by
  unfold Qx;simp_rw [Ql]
  exact Q08 (fun j : Fin (n.len+1)=>j.val< k.val) α.toOrderHom v.1
 rw [hsum_lt_k]
 have hdecomp : Qx v r =
   (∑ i : Fin (m.len+1),if (α.toOrderHom i).val< k.val then v.1 i else 0) +
   (∑ i : Fin (m.len+1),if i.val< r.val∧(α.toOrderHom i).val=k.val then v.1 i else 0):=by
  unfold Qx;rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hir : i.val< r.val
  ·have hle : (α.toOrderHom i).val≤ k.val:=α.toOrderHom.monotone (le_of_lt hir)
   rcases lt_or_eq_of_le hle with hlt | heq
   ·simp [hir,hlt,ne_of_lt hlt]
   ·simp [hir,heq]
  ·have hge : k.val≤ (α.toOrderHom i).val:=α.toOrderHom.monotone (by show r.val≤ i.val;omega)
   have hnot : ¬ (α.toOrderHom i).val< k.val:=not_lt_of_ge hge
   simp [hir,hnot]
 linarith
lemma Q2s {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI)
  (r : Fin (m.len+1)) (c : Fin (n.len+2)) (hc : c.val=(α.toOrderHom r).val+1) :
  (∑ j : Fin (m.len+2),if (Qf α r).toOrderHom j=c then Q9 r (v,t) j else 0) =
   Qp (_root_.stdSimplex.map (ConcreteCategory.hom α) v) (α.toOrderHom r) - (1 - (t : ℝ)):=by
 let k:=α.toOrderHom r
 rw [Zs r]
 have hr0 : (Qf α r).toOrderHom ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zq] at this;omega
 have hr1 : (Qf α r).toOrderHom ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩=c :=
  Fin.ext ((Zr α r).trans hc.symm)
 have hlt0 : (∑ i : Fin (m.len+1),if hlt : i.val< r.val then
   (if (Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0) else 0)=0:=by
  apply Finset.sum_eq_zero;intro i _
  split_ifs with hlt heq
  ·exfalso;have:=cA Fin.val heq;rw [XN α r i hlt] at this
   have : (α.toOrderHom i).val≤ k.val:=α.toOrderHom.monotone (le_of_lt hlt)
   omega
  ·rfl
  ·rfl
 have hgt_eq : (∑ i : Fin (m.len+1),if hgt : r.val< i.val then
   (if (Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ else 0) else 0) =
   ∑ i : Fin (m.len+1),if r.val< i.val∧(α.toOrderHom i).val=k.val then v.1 i else 0:=by
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hgt : r.val< i.val
  ·simp only [hgt,dite_true,Q0z r i hgt v t,true_and]
   have hiff : ((Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=c) ↔
     (α.toOrderHom i).val=k.val:=by
    constructor
    ·intro h;have:=cA Fin.val h;rw [XM α r i hgt] at this;omega
    ·intro h;apply Fin.ext;rw [XM α r i hgt];omega
   simp [hiff]
  ·simp [hgt]
 simp only [hr0,hr1,ite_false,ite_true,zero_add,hlt0,add_zero,Q38,hgt_eq]
 have hsum_le_k : Qp (_root_.stdSimplex.map (ConcreteCategory.hom α) v) k =
   ∑ i : Fin (m.len+1),if (α.toOrderHom i).val≤ k.val then v.1 i else 0:=by
  unfold Qp;simp_rw [Ql]
  exact Q08 (fun j : Fin (n.len+1)=>j.val≤ k.val) α.toOrderHom v.1
 rw [hsum_le_k]
 have hdecomp : (∑ i : Fin (m.len+1),if (α.toOrderHom i).val≤ k.val then v.1 i else 0) =
   Qp v r +
   (∑ i : Fin (m.len+1),if r.val< i.val∧(α.toOrderHom i).val=k.val then v.1 i else 0):=by
  unfold Qp;rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hir : i.val≤ r.val
  ·have hle : (α.toOrderHom i).val≤ k.val:=α.toOrderHom.monotone hir
   have hnot : ¬ r.val< i.val:=not_lt_of_ge hir
   simp [hir,hle,hnot]
  ·have hgt : r.val< i.val:=lt_of_not_ge hir
   have hge : k.val≤ (α.toOrderHom i).val:=α.toOrderHom.monotone (le_of_lt hgt)
   by_cases heq : (α.toOrderHom i).val=k.val
   ·simp [hir,hgt,heq]
   ·have hnot : ¬ (α.toOrderHom i).val≤ k.val:=fun h=>heq (le_antisymm h hge)
    simp [hir,hgt,heq,hnot]
 linarith
lemma Q3i {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI)
  (r : Fin (m.len+1)) (c : Fin (n.len+2))
  (hc1 : ¬ c.val< (α.toOrderHom r).val) (hc2 : ¬ c.val=(α.toOrderHom r).val)
  (hc3 : ¬ c.val=(α.toOrderHom r).val+1) :
  (∑ j : Fin (m.len+2),if (Qf α r).toOrderHom j=c then Q9 r (v,t) j else 0) =
   (_root_.stdSimplex.map (ConcreteCategory.hom α) v).1 ⟨c.val - 1,by have:=c.isLt;omega⟩:=by
 let k:=α.toOrderHom r
 rw [Zs r]
 have hr0 : (Qf α r).toOrderHom ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zq] at this;omega
 have hr1 : (Qf α r).toOrderHom ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩≠c:=fun h=>by
  have:=cA Fin.val h;rw [Zr] at this;omega
 have hlt0 : (∑ i : Fin (m.len+1),if hlt : i.val< r.val then
   (if (Qf α r).toOrderHom ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩=c then
    Q9 r (v,t) ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ else 0) else 0)=0:=by
  apply Finset.sum_eq_zero;intro i _
  split_ifs with hlt heq
  ·exfalso;have:=cA Fin.val heq;rw [XN α r i hlt] at this
   have : (α.toOrderHom i).val≤ k.val:=α.toOrderHom.monotone (le_of_lt hlt)
   omega
  ·rfl
  ·rfl
 simp only [hr0,hr1,ite_false,zero_add,hlt0]
 rw [Ql]
 refine Finset.sum_congr rfl fun i _=>?_
 change _=if α.toOrderHom i=⟨c.val - 1,by have:=c.isLt;omega⟩ then v.1 i else 0
 by_cases hgt : r.val< i.val
 ·simp only [hgt,dite_true,Q0z r i hgt v t]
  have hiff : ((Qf α r).toOrderHom ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩=c) ↔
    (α.toOrderHom i=⟨c.val - 1,by have:=c.isLt;omega⟩):=by
   constructor
   ·intro h;apply Fin.ext;have:=cA Fin.val h;rw [XM α r i hgt] at this;dsimp only;omega
   ·intro h;apply Fin.ext;rw [XM α r i hgt];have:=cA Fin.val h;dsimp only at this;omega
  simp [hiff]
 ·simp only [hgt,dite_false]
  have hne : α.toOrderHom i≠⟨c.val - 1,by have:=c.isLt;omega⟩:=fun h=>by
   have hval : (α.toOrderHom i).val=c.val - 1:=cA Fin.val h
   have hmono : (α.toOrderHom i).val≤ k.val:=α.toOrderHom.monotone (by show i.val≤ r.val;omega)
   omega
  simp [hne]
lemma Q15 {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI)
  (r : Fin (m.len+1)) (hr : (v,t)∈QE m.len r)
  (hk_mem : (_root_.stdSimplex.map (ConcreteCategory.hom α) v,t)∈QE n.len (α.toOrderHom r)) :
  _root_.stdSimplex.map (ConcreteCategory.hom (Qf α r)) (Xz r ⟨(v,t),hr⟩) =
   Xz (α.toOrderHom r) ⟨(_root_.stdSimplex.map (ConcreteCategory.hom α) v,t),hk_mem⟩:=by
 apply sEx
 ext c
 rw [Ql]
 change (∑ j : Fin (m.len+2),if (Qf α r).toOrderHom j=c then Q9 r (v,t) j else 0) =
  Q9 (α.toOrderHom r) (_root_.stdSimplex.map (ConcreteCategory.hom α) v,t) c
 unfold Q9
 split_ifs with hc1 hc2 hc3
 ·exact Q3d α v t r c hc1
 ·exact Q3m α v t r c hc2
 ·exact Q2s α v t r c hc3
 ·exact Q3i α v t r c hc1 hc2 hc3
lemma Q2u {m n : SimplexCategory} (α : m ⟶ n)
  (v : _root_.stdSimplex ℝ (Fin (m.len+1))) (t : uI) :
  (SSet.toTop.{u}.map (prod.map (SSet.stdSimplex.{u}.map α) (𝟙 _))) (Zz.{u} m (v,t)) =
   Zz.{u} n (_root_.stdSimplex.map (ConcreteCategory.hom α) v,t):=by
 obtain ⟨r,hr⟩:=XU (v,t)
 let k : Fin (n.len+1):=α.toOrderHom r
 have hsum_lt_k :
   Qx (_root_.stdSimplex.map (ConcreteCategory.hom α) v) k =
    ∑ i : Fin (m.len+1),if (α.toOrderHom i).val< k.val then v.1 i else 0:=by
  unfold Qx
  simp_rw [Ql]
  exact Q08 (fun j : Fin (n.len+1)=>j.val< k.val) α.toOrderHom v.1
 have hsum_le_k :
   Qp (_root_.stdSimplex.map (ConcreteCategory.hom α) v) k =
    ∑ i : Fin (m.len+1),if (α.toOrderHom i).val≤ k.val then v.1 i else 0:=by
  unfold Qp
  simp_rw [Ql]
  exact Q08 (fun j : Fin (n.len+1)=>j.val≤ k.val) α.toOrderHom v.1
 have hk_mem : (_root_.stdSimplex.map (ConcreteCategory.hom α) v,t)∈QE n.len k:=by
  constructor
  ·rw [hsum_lt_k]
   calc
    (∑ i : Fin (m.len+1),if (α.toOrderHom i).val< k.val then v.1 i else 0)
     ≤ ∑ i : Fin (m.len+1),if i.val< r.val then v.1 i else 0:=by
       refine Finset.sum_le_sum fun i _=>?_
       split_ifs with h1 h2 h2
       ·exact le_rfl
       ·exfalso
        have hir : r≤ i:=by show r.val≤ i.val;omega
        exact not_lt_of_ge (α.toOrderHom.monotone hir) h1
       ·exact v.2.1 i
       ·exact le_rfl
    _≤ 1 - (t : ℝ):=hr.1
  ·rw [hsum_le_k]
   calc
    1 - (t : ℝ)≤ Qp v r:=hr.2
    _≤ ∑ i : Fin (m.len+1),if (α.toOrderHom i).val≤ k.val then v.1 i else 0:=by
       refine Finset.sum_le_sum fun i _=>?_
       split_ifs with h1 h2 h2
       ·exact le_rfl
       ·exfalso;exact h2 (α.toOrderHom.monotone h1)
       ·exact v.2.1 i
       ·exact le_rfl
 rw [Zu.{u} m r (v,t) hr,Zu.{u} n k _ hk_mem]
 have hshuf:=Q1i.{u} α r
 have hcoord:=Q15 α v t r hr hk_mem
 unfold X6
 rw [← hcoord]
 have hnat:=SimplexCategory.toTopHomeo_symm_naturality_apply.{u} (Qf α r) (Xz r ⟨(v,t),hr⟩)
 rw [hnat]
 change (SSet.toTop.{u}.map (QN.{u} m.len r) ≫
   SSet.toTop.{u}.map (prod.map (SSet.stdSimplex.{u}.map α) (𝟙 _)))
   ((SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (m.len+1))).symm (Xz r ⟨(v,t),hr⟩)) =
  (SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map (Qf α r)) ≫ SSet.toTop.{u}.map (QN.{u} n.len k))
   ((SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (m.len+1))).symm (Xz r ⟨(v,t),hr⟩))
 rw [← SSet.toTop.{u}.map_comp,← SSet.toTop.{u}.map_comp,hshuf]
lemma ZX {A : SSet.{u}} {Y : TopCat.{u}}
  (g : SSet.toTop.{u}.obj A ⟶ Y) (n : SimplexCategoryᵒᵖ) (a : A.obj n)
  (u : _root_.stdSimplex ℝ (Fin (n.unop.len+1))) :
  (TopCat.toSSetObjEquiv Y n) ((sSetTopAdj.homEquiv A Y g).app n a) u =
   g ((SSet.toTop.{u}.map (SSet.yonedaEquiv.symm a))
    ((SimplexCategory.toTopHomeo.{u} n.unop).symm u)):=by
 have h:=@Presheaf.uliftYonedaAdjunction_homEquiv_app.{0,0,u,0,u+1}
  SimplexCategory _ TopCat.{u} _ SimplexCategory.toTop.{u} _
  (CategoryTheory.Functor.leftKanExtension
   (uliftYoneda.{u} (C:=SimplexCategory)) SimplexCategory.toTop.{u})
  (CategoryTheory.Functor.leftKanExtensionUnit
   (uliftYoneda.{u} (C:=SimplexCategory)) SimplexCategory.toTop.{u})
  _ A Y g n a
 exact cA (fun x=>(TopCat.toSSetObjEquiv Y n) x u) h
def Q0c (A : SSet.{u}) :
  SSet.toTop.{u}.obj A ⟶
   TopCat.of C(uI,SSet.toTop.{u}.obj (A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))):=by
 let Z : TopCat.{u} :=
  TopCat.of C(uI,SSet.toTop.{u}.obj (A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)))
 let η : A ⟶ TopCat.toSSet.{u}.obj Z:={
  app:=fun n=>TypeCat.ofHom fun a =>
   (TopCat.toSSetObjEquiv Z n).symm
    (ContinuousMap.curry
     (((SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm a) (𝟙 _))).hom).comp
      (Zz.{u} n.unop)))
  naturality:=fun m n f=>by
   ext a
   apply (TopCat.toSSetObjEquiv Z n).injective
   apply ContinuousMap.ext
   intro v
   apply ContinuousMap.ext
   intro t
   have hnat:=TopCat.toSSetObjEquiv_naturality_apply f.unop
    ((TopCat.toSSetObjEquiv Z m).symm
     (ContinuousMap.curry
      (((SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm a) (𝟙 _))).hom).comp
       (Zz.{u} m.unop)))) v
   have h1:=ContinuousMap.congr_fun hnat t
   simp only [Equiv.apply_symm_apply] at h1 ⊢
   change (SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm (A.map f a)) (𝟙 _)))
     (Zz.{u} n.unop (v,t))=_
   have hy : SSet.yonedaEquiv.symm (A.map f a) =
     SSet.stdSimplex.{u}.map f.unop ≫ SSet.yonedaEquiv.symm a:=by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply]
    rfl
   have hpm : prod.map (SSet.stdSimplex.{u}.map f.unop ≫ SSet.yonedaEquiv.symm a)
      (𝟙 (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))) =
     prod.map (SSet.stdSimplex.{u}.map f.unop) (𝟙 _) ≫
      prod.map (SSet.yonedaEquiv.symm a) (𝟙 _):=by
    apply prod.hom_ext <;> simp
   rw [hy,hpm,SSet.toTop.{u}.map_comp]
   change (SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm a) (𝟙 _)))
     ((SSet.toTop.{u}.map (prod.map (SSet.stdSimplex.{u}.map f.unop) (𝟙 _)))
      (Zz.{u} n.unop (v,t)))=_
   rw [Q2u.{u} f.unop v t]
   exact h1.symm
 }
 exact (sSetTopAdj.homEquiv A Z).symm η
def ZO (A : SSet.{u}) :
  C((SSet.toTop.{u}.obj A)×uI,
   SSet.toTop.{u}.obj (A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))) :=
 ContinuousMap.uncurry (Q0c A).hom
lemma Q13 (A : SSet.{u}) (t0 : uI) (c : Fin 2)
  (hpt : ∀ (n : SimplexCategory) (u : _root_.stdSimplex ℝ (Fin (n.len+1))),
   Zz.{u} n (u,t0) =
    (SSet.toTop.{u}.map (Qr (SSet.stdSimplex.{u}.obj n) c))
     ((SimplexCategory.toTopHomeo.{u} n).symm u))
  (x : SSet.toTop.{u}.obj A) :
  ZO A (x,t0)=(SSet.toTop.{u}.map (Qr A c)) x:=by
 let Z : TopCat.{u} :=
  TopCat.of C(uI,SSet.toTop.{u}.obj (A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)))
 let evt : Z ⟶ SSet.toTop.{u}.obj (A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)) :=
  TopCat.ofHom ⟨fun g=>g t0,continuous_eval_const t0⟩
 have hmorph : Q0c A ≫ evt=SSet.toTop.{u}.map (Qr A c):=by
  apply (sSetTopAdj.homEquiv A _).injective
  rw [sSetTopAdj.homEquiv_naturality_right]
  unfold Q0c
  rw [Equiv.apply_symm_apply]
  ext n a
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro u
  have hrhs:=ZX (SSet.toTop.{u}.map (Qr A c)) n a u
  change (SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm a) (𝟙 _))) (Zz.{u} n.unop (u,t0)) =
   (TopCat.toSSetObjEquiv _ n)
    ((sSetTopAdj.homEquiv A _ (SSet.toTop.{u}.map (Qr A c))).app n a) u
  rw [hrhs,hpt n.unop u]
  change (SSet.toTop.{u}.map (Qr (SSet.stdSimplex.{u}.obj n.unop) c) ≫
    SSet.toTop.{u}.map (prod.map (SSet.yonedaEquiv.symm a) (𝟙 _)))
    ((SimplexCategory.toTopHomeo.{u} n.unop).symm u) =
   (SSet.toTop.{u}.map (SSet.yonedaEquiv.symm a) ≫ SSet.toTop.{u}.map (Qr A c))
    ((SimplexCategory.toTopHomeo.{u} n.unop).symm u)
  rw [← SSet.toTop.{u}.map_comp,← SSet.toTop.{u}.map_comp,Q35]
 exact congrFun (cA DFunLike.coe (cA TopCat.Hom.hom hmorph)) x
lemma Q3a (A : SSet.{u}) (x : SSet.toTop.{u}.obj A) :
  ZO A (x,0)=(SSet.toTop.{u}.map (Qr A 0)) x :=
 Q13 A 0 0 Q4d x
lemma Q3k (A : SSet.{u}) (x : SSet.toTop.{u}.obj A) :
  ZO A (x,1)=(SSet.toTop.{u}.map (Qr A 1)) x :=
 Q13 A 1 1 Q4s x
def Zj {A B : SSet.{u}} {f₀ f₁ : A ⟶ B}
  (H : A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ B)
  (h₀ : Qr A 0 ≫ H=f₀) (h₁ : Qr A 1 ≫ H=f₁) :
  cH (SSet.toTop.{u}.map f₀).hom (SSet.toTop.{u}.map f₁).hom where
 toFun p:=(SSet.toTop.{u}.map H) (ZO A (p.2,p.1))
 continuous_toFun :=
  (SSet.toTop.{u}.map H).hom.continuous.comp
   ((ZO A).continuous.comp (cS.prodMk cF))
 map_zero_left x:=by
  dsimp only
  rw [Q3a A x]
  change (SSet.toTop.{u}.map (Qr A 0) ≫ SSet.toTop.{u}.map H) x=(SSet.toTop.{u}.map f₀) x
  rw [← CategoryTheory.Functor.map_comp,h₀]
 map_one_left x:=by
  dsimp only
  rw [Q3k A x]
  change (SSet.toTop.{u}.map (Qr A 1) ≫ SSet.toTop.{u}.map H) x=(SSet.toTop.{u}.map f₁) x
  rw [← CategoryTheory.Functor.map_comp,h₁]
lemma Xr {A B : SSet.{u}}
  (f : A ⟶ B) (g : B ⟶ A)
  (H₁ : A ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ A)
  (h₁₀ : Qr A 0 ≫ H₁=f ≫ g) (h₁₁ : Qr A 1 ≫ H₁=𝟙 A)
  (H₂ : B ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ B)
  (h₂₀ : Qr B 0 ≫ H₂=g ≫ f) (h₂₁ : Qr B 1 ≫ H₂=𝟙 B) :
  OMA.S_mo_415439.realizesEquivalence f:=by
 have hcomp₁ : (SSet.toTop.{u}.map g).hom.comp (SSet.toTop.{u}.map f).hom =
   (SSet.toTop.{u}.map (f ≫ g)).hom:=by
  rw [CategoryTheory.Functor.map_comp];rfl
 have hid₁ : cId (SSet.toTop.{u}.obj A)=(SSet.toTop.{u}.map (𝟙 A)).hom:=by
  rw [CategoryTheory.Functor.map_id];rfl
 have hcomp₂ : (SSet.toTop.{u}.map f).hom.comp (SSet.toTop.{u}.map g).hom =
   (SSet.toTop.{u}.map (g ≫ f)).hom:=by
  rw [CategoryTheory.Functor.map_comp];rfl
 have hid₂ : cId (SSet.toTop.{u}.obj B)=(SSet.toTop.{u}.map (𝟙 B)).hom:=by
  rw [CategoryTheory.Functor.map_id];rfl
 refine ⟨{
  toFun:=(SSet.toTop.{u}.map f).hom
  invFun:=(SSet.toTop.{u}.map g).hom
  left_inv:=⟨ContinuousMap.Homotopy.cast
   (Zj H₁ h₁₀ h₁₁) hcomp₁.symm hid₁.symm⟩
  right_inv:=⟨ContinuousMap.Homotopy.cast
   (Zj H₂ h₂₀ h₂₁) hcomp₂.symm hid₂.symm⟩
 },rfl⟩
end
section
lemma Q0d {P B : SSet.{u}} (p : P ⟶ B)
  {α : Type*} {A₁ A₂ : α→ SSet.{u}} {g : (a : α)→ A₁ a ⟶ A₂ a}
  (hg : ∀ a,HasLiftingProperty (g a) p)
  {X₁ X₂ : SSet.{u}} {f : X₁ ⟶ X₂} (ac : HomotopicalAlgebra.AttachCells g f) :
  HasLiftingProperty f p:=by
 refine ⟨fun {top bot} sq=>?_⟩
 have hcell : ∀ i : ac.ι,CommSq (ac.cofan₁.inj i ≫ ac.g₁ ≫ top) (g (ac.π i)) p
   (ac.cofan₂.inj i ≫ ac.g₂ ≫ bot):=by
  intro i
  refine ⟨?_⟩
  calc
   (ac.cofan₁.inj i ≫ ac.g₁ ≫ top) ≫ p
    =ac.cofan₁.inj i ≫ ac.g₁ ≫ top ≫ p:=by simp only [Category.assoc]
   _=ac.cofan₁.inj i ≫ ac.g₁ ≫ f ≫ bot:=by rw [sq.w]
   _=(ac.cofan₁.inj i ≫ ac.m) ≫ ac.g₂ ≫ bot:=by
      simp only [Category.assoc,ac.isPushout.w_assoc]
   _=g (ac.π i) ≫ ac.cofan₂.inj i ≫ ac.g₂ ≫ bot:=by rw [ac.hm,Category.assoc]
 have : ∀ i : ac.ι,HasLiftingProperty (g (ac.π i)) p:=fun i=>hg (ac.π i)
 let l_cell (i : ac.ι) : A₂ (ac.π i) ⟶ P:=(hcell i).lift
 let l_cof : ac.cofan₂.pt ⟶ P:=ac.isColimit₂.desc (Cofan.mk P l_cell)
 have hl_cof_left : ac.m ≫ l_cof=ac.g₁ ≫ top:=by
  refine ac.isColimit₁.hom_ext fun j=>?_
  calc
   ac.cofan₁.inj j.as ≫ ac.m ≫ l_cof
    =(ac.cofan₁.inj j.as ≫ ac.m) ≫ l_cof:=(Category.assoc _ _ _).symm
   _=g (ac.π j.as) ≫ ac.cofan₂.inj j.as ≫ l_cof:=by rw [ac.hm,Category.assoc]
   _=g (ac.π j.as) ≫ l_cell j.as:=by
      congr 1;exact ac.isColimit₂.fac (Cofan.mk P l_cell) j
   _=ac.cofan₁.inj j.as ≫ ac.g₁ ≫ top:=(hcell j.as).fac_left
 have hl_cof_right : l_cof ≫ p=ac.g₂ ≫ bot:=by
  refine ac.isColimit₂.hom_ext fun j=>?_
  calc
   ac.cofan₂.inj j.as ≫ l_cof ≫ p
    =(ac.cofan₂.inj j.as ≫ l_cof) ≫ p:=(Category.assoc _ _ _).symm
   _=l_cell j.as ≫ p:=by
      congr 1;exact ac.isColimit₂.fac (Cofan.mk P l_cell) j
   _=ac.cofan₂.inj j.as ≫ ac.g₂ ≫ bot:=(hcell j.as).fac_right
 let l : X₂ ⟶ P:=ac.isPushout.desc top l_cof hl_cof_left.symm
 refine ⟨⟨l,ac.isPushout.inl_desc top l_cof hl_cof_left.symm,?_⟩⟩
 refine ac.isPushout.hom_ext ?_ ?_
 ·rw [← Category.assoc,ac.isPushout.inl_desc,sq.w]
 ·rw [← Category.assoc,ac.isPushout.inr_desc,hl_cof_right]
lemma Z0 {P B : SSet.{u}} (p : P ⟶ B)
  (hp : ∀ n : ℕ,HasLiftingProperty (SSet.boundary n).ι p)
  {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
  HasLiftingProperty i p:=by
 let rcc:=SSet.relativeCellComplexOfMono i
 let Pset : MorphismProperty SSet.{u}:=MorphismProperty.ofHoms (fun _ : Unit=>p)
 let W : MorphismProperty SSet.{u}:=MorphismProperty.llp Pset
 have hstep : ∀ (n : ℕ) (hn : ¬ IsMax n),
   W (rcc.toTransfiniteCompositionOfShape.F.map (homOfLE (Order.le_succ n))):=by
  intro n hn U V q hq
  rcases hq with ⟨_⟩
  exact Q0d p (fun _=>hp n) (rcc.attachCells n hn)
 have htc : W.transfiniteCompositionsOfShape ℕ i :=
  ⟨MorphismProperty.TransfiniteCompositionOfShape.mk rcc.toTransfiniteCompositionOfShape hstep⟩
 exact (MorphismProperty.isStableUnderTransfiniteCompositionOfShape_llp Pset ℕ).le i htc p ⟨()⟩
lemma Q00 {P B : SSet.{u}} (p : P ⟶ B)
  (hp : ∀ n : ℕ,HasLiftingProperty (SSet.boundary n).ι p) :
  OMA.S_mo_415439.realizesEquivalence p:=by
 have hmono_init : Mono (initial.to B):=by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro x
  let ev:=(evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  have hc:=isColimitOfPreserves ev initialIsInitial
  let cEmpty : Cocone (Functor.empty.{0} SSet.{u} ⋙ ev) :=
   {pt:=PEmpty.{u+1},ι:={ app:=fun j=>j.as.elim } }
  exact ((hc.desc cEmpty) x).elim
 have : HasLiftingProperty (initial.to B) p:=Z0 p hp (initial.to B)
 have hsq_sec : CommSq (initial.to P) (initial.to B) p (𝟙 B):=⟨initial.hom_ext _ _⟩
 let s : B ⟶ P:=hsq_sec.lift
 have hsp : s ≫ p=𝟙 B:=hsq_sec.fac_right
 let iCyl : P ⨿ P ⟶ P ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) :=
  coprod.desc (Qr P 0) (Qr P 1)
 have hmono_cyl : Mono iCyl:=by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  let ev:=(evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  have hc : IsColimit (ev.mapCocone (BinaryCofan.mk (coprod.inl : P ⟶ P ⨿ P) coprod.inr)) :=
   isColimitOfPreserves ev (coprodIsCoprod P P)
  rw [CategoryTheory.mono_iff_injective]
  intro x y hxy
  have hcases : ∀ z : (P ⨿ P).obj n,
    (∃ a : P.obj n,(coprod.inl : P ⟶ P ⨿ P).app n a=z) ∨
    (∃ a : P.obj n,(coprod.inr : P ⟶ P ⨿ P).app n a=z):=by
   intro z
   obtain ⟨j,a,rfl⟩:=Types.jointly_surjective_of_isColimit hc z
   cases j with | mk j =>
   cases j
   ·exact Or.inl ⟨a,rfl⟩
   ·exact Or.inr ⟨a,rfl⟩
  let pfst : P ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ P:=prod.fst
  let psnd : P ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶
    SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1):=prod.snd
  have hfst_inl : ∀ a : P.obj n,
    (pfst.app n (iCyl.app n ((coprod.inl : P ⟶ P ⨿ P).app n a)))=a:=by
   intro a
   change ((coprod.inl ≫ iCyl ≫ pfst).app n) a=a
   have h : coprod.inl ≫ iCyl ≫ pfst=𝟙 P:=by
    rw [← Category.assoc,coprod.inl_desc,Qr,prod.lift_fst]
   rw [h];rfl
  have hfst_inr : ∀ a : P.obj n,
    (pfst.app n (iCyl.app n ((coprod.inr : P ⟶ P ⨿ P).app n a)))=a:=by
   intro a
   change ((coprod.inr ≫ iCyl ≫ pfst).app n) a=a
   have h : coprod.inr ≫ iCyl ≫ pfst=𝟙 P:=by
    rw [← Category.assoc,coprod.inr_desc,Qr,prod.lift_fst]
   rw [h];rfl
  have hsnd_inl : ∀ a : P.obj n,
    (SSet.stdSimplex.objEquiv (psnd.app n (iCyl.app n ((coprod.inl : P ⟶ P ⨿ P).app n a)))).toOrderHom 0=0:=by
   intro a
   have h : (coprod.inl ≫ iCyl ≫ psnd)=Qz P 0:=by
    rw [← Category.assoc,coprod.inl_desc,Qr,prod.lift_snd]
   have h1 : psnd.app n (iCyl.app n ((coprod.inl : P ⟶ P ⨿ P).app n a)) =
     (Qz P 0).app n a :=
    congrFun (cA (fun η=>η.app n) h) a
   rw [h1]
   simp [Qz]
  have hsnd_inr : ∀ a : P.obj n,
    (SSet.stdSimplex.objEquiv (psnd.app n (iCyl.app n ((coprod.inr : P ⟶ P ⨿ P).app n a)))).toOrderHom 0=1:=by
   intro a
   have h : (coprod.inr ≫ iCyl ≫ psnd)=Qz P 1:=by
    rw [← Category.assoc,coprod.inr_desc,Qr,prod.lift_snd]
   have h1 : psnd.app n (iCyl.app n ((coprod.inr : P ⟶ P ⨿ P).app n a)) =
     (Qz P 1).app n a :=
    congrFun (cA (fun η=>η.app n) h) a
   rw [h1]
   simp [Qz]
  rcases hcases x with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hcases y with ⟨b,rfl⟩ | ⟨b,rfl⟩
  ·have hab:=cA (pfst.app n) hxy
   rw [hfst_inl,hfst_inl] at hab
   rw [hab]
  ·exfalso
   have h01:=cA (fun z=>(SSet.stdSimplex.objEquiv (psnd.app n z)).toOrderHom 0) hxy
   rw [hsnd_inl,hsnd_inr] at h01
   exact Fin.zero_ne_one h01
  ·exfalso
   have h10:=cA (fun z=>(SSet.stdSimplex.objEquiv (psnd.app n z)).toOrderHom 0) hxy
   rw [hsnd_inr,hsnd_inl] at h10
   exact Fin.zero_ne_one h10.symm
  ·have hab:=cA (pfst.app n) hxy
   rw [hfst_inr,hfst_inr] at hab
   rw [hab]
 have : HasLiftingProperty iCyl p:=Z0 p hp iCyl
 have hsq_hom : CommSq (coprod.desc (p ≫ s) (𝟙 P)) iCyl p (prod.fst ≫ p):=by
  refine ⟨?_⟩
  apply coprod.hom_ext
  ·rw [coprod.inl_desc_assoc,coprod.inl_desc_assoc,Category.assoc,hsp,Category.comp_id,
    Qr,prod.lift_fst_assoc,Category.id_comp]
  ·rw [coprod.inr_desc_assoc,coprod.inr_desc_assoc,Category.id_comp,
    Qr,prod.lift_fst_assoc,Category.id_comp]
 let H₁ : P ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ P:=hsq_hom.lift
 have h₁₀ : Qr P 0 ≫ H₁=p ≫ s:=by
  calc
   Qr P 0 ≫ H₁=(coprod.inl ≫ iCyl) ≫ H₁:=by rw [coprod.inl_desc]
   _=coprod.inl ≫ (iCyl ≫ H₁):=Category.assoc _ _ _
   _=coprod.inl ≫ coprod.desc (p ≫ s) (𝟙 P):=by rw [hsq_hom.fac_left]
   _=p ≫ s:=coprod.inl_desc _ _
 have h₁₁ : Qr P 1 ≫ H₁=𝟙 P:=by
  calc
   Qr P 1 ≫ H₁=(coprod.inr ≫ iCyl) ≫ H₁:=by rw [coprod.inr_desc]
   _=coprod.inr ≫ (iCyl ≫ H₁):=Category.assoc _ _ _
   _=coprod.inr ≫ coprod.desc (p ≫ s) (𝟙 P):=by rw [hsq_hom.fac_left]
   _=𝟙 P:=coprod.inr_desc _ _
 let H₂ : B ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ B:=prod.fst
 have h₂₀ : Qr B 0 ≫ H₂=s ≫ p:=by
  rw [hsp];exact prod.lift_fst (𝟙 B) (Qz B 0)
 have h₂₁ : Qr B 1 ≫ H₂=𝟙 B :=
  prod.lift_fst (𝟙 B) (Qz B 1)
 exact Xr p s H₁ h₁₀ h₁₁ H₂ h₂₀ h₂₁
end
end
section
open SSet
section
structure ExpSpace (T Y : TopCat.{u}) where
 fn : C(T,Y)
 nbhds : Set (Opens T×Opens Y)
 mapsTo : ∀ p∈nbhds,Set.MapsTo fn p.1 p.2
 downward : ∀ W₁ W₂ : Opens T,∀ V : Opens Y,W₁≤ W₂→ (W₂,V)∈nbhds→ (W₁,V)∈nbhds
 covers : ∀ (t : T) (V : Opens Y),fn t∈V→ ∃ W : Opens T,t∈W∧(W,V)∈nbhds
instance instTopExpSpace (T Y : TopCat.{u}) : tSp (ExpSpace T Y) :=
 TopologicalSpace.generateFrom { S | ∃ p : Opens T×Opens Y,S={ e : ExpSpace T Y | p∈e.nbhds } }
lemma Q0n {T Y : TopCat.{u}} (W : Opens T) (V : Opens Y) :
  IsOpen ({ e : ExpSpace T Y | (W,V)∈e.nbhds }) :=
 TopologicalSpace.isOpen_generateFrom_of_mem ⟨(W,V),rfl⟩
def Q52 (T Y : TopCat.{u}) :
  C((TopCat.of (ExpSpace T Y))×T,Y) where
 toFun p:=p.1.fn p.2
 continuous_toFun:=by
  rw [continuous_def]
  intro V hV
  let Vopen : Opens Y:=⟨V,hV⟩
  have heq : (fun p : ExpSpace T Y×T=>p.1.fn p.2) ⁻¹' V =
    ⋃ W : Opens T,({ e : ExpSpace T Y | (W,Vopen)∈e.nbhds }×ˢ(W : Set T)):=by
   ext ⟨e,t⟩
   simp only [sPe,sIU,Set.mem_prod,Set.mem_ofPred_eq]
   constructor
   ·intro h
    obtain ⟨W,htW,hWV⟩:=e.covers t Vopen h
    exact ⟨W,hWV,htW⟩
   ·rintro ⟨W,hWV,htW⟩
    exact e.mapsTo (W,Vopen) hWV htW
  rw [heq]
  exact isOpen_iUnion fun W=>(Q0n W Vopen).prod W.isOpen
def Q4i {T Y : TopCat.{u}} {Z : Type u} [tSp Z]
  (h : C(Z×T,Y)) : C(Z,ExpSpace T Y) where
 toFun z:={
  fn:=⟨fun t=>h (z,t),h.continuous.comp (cK.prodMk cI)⟩
  nbhds:={ p | ∃ U : Opens Z,z∈U∧∀ z'∈U,Set.MapsTo (fun t=>h (z',t)) p.1 p.2 }
  mapsTo:=fun p ⟨U,hzU,hU⟩=>hU z hzU
  downward:=fun W₁ W₂ V hle ⟨U,hzU,hU⟩ =>
   ⟨U,hzU,fun z' hz' t ht=>hU z' hz' (hle ht)⟩
  covers:=fun t V hmem=>by
   have hopen : IsOpen (h ⁻¹' (V : Set Y)):=V.isOpen.preimage h.continuous
   obtain ⟨U,W,hU,hW,hzU,htW,hUW⟩ :=
    isOpen_prod_iff.mp hopen z t hmem
   exact ⟨⟨W,hW⟩,htW,⟨U,hU⟩,hzU,fun z' hz' t' ht'=>hUW (Set.mk_mem_prod hz' ht')⟩
 }
 continuous_toFun:=by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨⟨W,V⟩,rfl⟩
  change IsOpen { z : Z | (W,V)∈{ p : Opens T×Opens Y |
    ∃ U : Opens Z,z∈U∧∀ z'∈U,Set.MapsTo (fun t=>h (z',t)) p.1 p.2 } }
  have hset : { z : Z | (W,V)∈{ p : Opens T×Opens Y |
    ∃ U : Opens Z,z∈U∧∀ z'∈U,Set.MapsTo (fun t=>h (z',t)) p.1 p.2 } } =
    ⋃ (U : Opens Z) (_ : ∀ z'∈U,Set.MapsTo (fun t=>h (z',t)) W V),(U : Set Z):=by
   ext z
   simp only [Set.mem_ofPred_eq,sIU]
   exact ⟨fun ⟨U,hzU,hU⟩=>⟨U,hU,hzU⟩,fun ⟨U,hU,hzU⟩=>⟨U,hzU,hU⟩⟩
  rw [hset]
  exact isOpen_iUnion fun U=>isOpen_iUnion fun _=>U.isOpen
def Q4v {T Y : TopCat.{u}} (e₁ e₂ : ExpSpace T Y) (hfn : e₁.fn=e₂.fn) :
  ExpSpace T Y where
 fn:=e₁.fn
 nbhds:=e₁.nbhds∩e₂.nbhds
 mapsTo p hp:=e₁.mapsTo p hp.1
 downward W₁ W₂ V hle hp:=⟨e₁.downward W₁ W₂ V hle hp.1,e₂.downward W₁ W₂ V hle hp.2⟩
 covers t V hmem:=by
  obtain ⟨W₁,ht1,h1⟩:=e₁.covers t V hmem
  obtain ⟨W₂,ht2,h2⟩:=e₂.covers t V (hfn ▸ hmem)
  exact ⟨W₁ ⊓ W₂,⟨ht1,ht2⟩,
   e₁.downward (W₁ ⊓ W₂) W₁ V inf_le_left h1,
   e₂.downward (W₁ ⊓ W₂) W₂ V inf_le_right h2⟩
end
section
def QJ (m : ℕ) : Set (stdSimplex ℝ (Fin (m+2))) :=
 {u | ∃ k : Fin (m+2),u.1 k=0 }
def XW (m : ℕ) (k : Fin (m+2)) : Set (stdSimplex ℝ (Fin (m+2))) :=
 {u | u.1 k=0 }
lemma Q0b (m : ℕ) (k : Fin (m+2)) : IsClosed (XW m k) :=
 isClosed_eq ((continuous_apply k).comp cV) cK
lemma Q33 (m : ℕ) : IsClosed (QJ m):=by
 have heq : QJ m=⋃ k : Fin (m+2),XW m k:=by
  ext u;simp [QJ,XW]
 rw [heq]
 exact isClosed_iUnion_of_finite (Q0b m)
def X0 {m : ℕ} (k : Fin (m+2)) (u : XW m k) :
  stdSimplex ℝ (Fin (m+1)) where
 val i:=u.1.1 (Fin.succAbove k i)
 property:=by
  constructor
  ·intro i;exact u.1.2.1 _
  ·have hsum:=Fin.sum_univ_succAbove (fun j : Fin (m+2)=>u.1.1 j) k
   have hk0 : u.1.1 k=0:=u.2
   rw [hk0,zero_add] at hsum
   exact hsum.symm.trans u.1.2.2
lemma Q0w {m : ℕ} (k : Fin (m+2)) :
  Continuous (X0 (m:=m) k):=by
 refine cMk ?_ _
 refine continuous_pi fun i=>?_
 exact ((continuous_apply (Fin.succAbove k i)).comp cV).comp cV
lemma XO {m : ℕ} (k : Fin (m+2)) (u : XW m k) :
  stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ k)) (X0 k u)=u.1:=by
 apply sEx
 ext j
 rw [Ql]
 change (∑ i : Fin (m+1),if Fin.succAbove k i=j then u.1.1 (Fin.succAbove k i) else 0)=u.1.1 j
 by_cases hj : j=k
 ·subst hj
  have hzero : ∀ i : Fin (m+1),Fin.succAbove j i≠j:=Fin.succAbove_ne j
  simp [hzero]
  exact u.2.symm
 ·obtain ⟨i,rfl⟩:=Fin.exists_succAbove_eq hj
  rw [Finset.sum_eq_single i]
  ·simp
  ·intro i' _ hi'
   have : Fin.succAbove k i'≠Fin.succAbove k i :=
    fun h=>hi' (Fin.succAbove_right_injective h)
   simp [this]
  ·intro h;exact (h (fMU i)).elim
def Q8 {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) : ℝ :=
 1 - ((m+2 : ℕ) : ℝ)*(Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i))
lemma Xc (m : ℕ) :
  Continuous (Q8 (m:=m)):=by
 unfold Q8
 refine cK.sub (cK.mul ?_)
 have hcont : ∀ (s : Finset (Fin (m+2))) (hs : s.Nonempty),
   Continuous (fun u : stdSimplex ℝ (Fin (m+2))=>s.inf' hs (fun i=>u.1 i)):=by
  intro s
  induction s using Finset.induction with
  | empty=>intro hs;exact (Finset.not_nonempty_empty hs).elim
  | @insert a s has ih =>
   intro _
   by_cases hs : s.Nonempty
   ·have heq : (fun u : stdSimplex ℝ (Fin (m+2)) =>
      (insert a s).inf' (Finset.insert_nonempty a s) (fun i=>u.1 i)) =
      (fun u=>min (u.1 a) (s.inf' hs (fun i=>u.1 i))):=by
     ext u
     exact Finset.inf'_insert hs (fun i=>u.1 i)
    rw [heq]
    exact ((continuous_apply a).comp cV).min (ih hs)
   ·have hs' : s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    subst hs'
    have heq : (fun u : stdSimplex ℝ (Fin (m+2)) =>
      (insert a ∅ : Finset (Fin (m+2))).inf' (Finset.insert_nonempty a ∅) (fun i=>u.1 i)) =
      (fun u=>u.1 a):=by
     ext u;simp
    rw [heq]
    exact (continuous_apply a).comp cV
 exact hcont Finset.univ Finset.univ_nonempty
lemma Q4u {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  0≤ Q8 u:=by
 unfold Q8
 have hle : ((m+2 : ℕ) : ℝ)*Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i) ≤
   ∑ i : Fin (m+2),u.1 i:=by
  calc
   ((m+2 : ℕ) : ℝ)*Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i)
    =∑ _i : Fin (m+2),Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i):=by
      simp
   _≤ ∑ i : Fin (m+2),u.1 i :=
      Finset.sum_le_sum fun i _=>Finset.inf'_le (fun j=>u.1 j) (fMU i)
 rw [u.2.2] at hle
 linarith
lemma Zc {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  Q8 u≤ 1:=by
 unfold Q8
 have hmin : 0≤ Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i) :=
  (Finset.le_inf'_iff _ _).mpr fun i _=>u.2.1 i
 have hpos : (0 : ℝ)≤ ((m+2 : ℕ) : ℝ):=by positivity
 nlinarith
lemma QW {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  Q8 u=1↔u∈QJ m:=by
 unfold Q8 QJ
 have hm : ((m+2 : ℕ) : ℝ)≠0:=by positivity
 constructor
 ·intro h
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i)=0:=by
   have : ((m+2 : ℕ) : ℝ)*Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i)=0:=by linarith
   exact (mul_eq_zero.mp this).resolve_left hm
  obtain ⟨k,_,hk⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i=>u.1 i)
  exact ⟨k,hk.symm.trans hinf⟩
 ·rintro ⟨k,hk⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i)≤ 0 :=
   (Finset.inf'_le (fun i=>u.1 i) (fMU k)).trans (le_of_eq hk)
  have hge : 0≤ Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i) :=
   (Finset.le_inf'_iff _ _).mpr fun i _=>u.2.1 i
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i=>u.1 i)=0:=le_antisymm hle hge
  rw [hinf,mul_zero,sub_zero]
def Xe {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) (c : ℝ)
  (hc_pos : 0< c) (hc_ge : Q8 u≤ c) : stdSimplex ℝ (Fin (m+2)) where
 val i:=1 / ((m+2 : ℕ) : ℝ)+(u.1 i - 1 / ((m+2 : ℕ) : ℝ)) / c
 property:=by
  have hm_pos : (0 : ℝ)< ((m+2 : ℕ) : ℝ):=by positivity
  constructor
  ·intro i
   have hmin : Finset.univ.inf' Finset.univ_nonempty (fun j=>u.1 j)≤ u.1 i :=
    Finset.inf'_le (fun j=>u.1 j) (fMU i)
   have h1 : 1 - ((m+2 : ℕ) : ℝ)*u.1 i≤ c:=by
    unfold Q8 at hc_ge
    nlinarith
   have h2 : 1 / ((m+2 : ℕ) : ℝ) - u.1 i≤ c / ((m+2 : ℕ) : ℝ):=by
    rw [le_div_iff₀ hm_pos,sub_mul,one_div_mul_cancel (ne_of_gt hm_pos)]
    linarith
   have h3 : (1 / ((m+2 : ℕ) : ℝ) - u.1 i) / c≤ 1 / ((m+2 : ℕ) : ℝ):=by
    rw [div_le_iff₀ hc_pos]
    linarith [show (1 / ((m+2 : ℕ) : ℝ))*c=c / ((m+2 : ℕ) : ℝ) by ring]
   linarith [show (u.1 i - 1 / ((m+2 : ℕ) : ℝ)) / c=-((1 / ((m+2 : ℕ) : ℝ) - u.1 i) / c) by ring]
  ·have hsum :
     ∑ i : Fin (m+2),(1 / ((m+2 : ℕ) : ℝ)+(u.1 i - 1 / ((m+2 : ℕ) : ℝ)) / c) =
     ((m+2 : ℕ) : ℝ)*(1 / ((m+2 : ℕ) : ℝ)) +
      ((∑ i : Fin (m+2),u.1 i) - ((m+2 : ℕ) : ℝ)*(1 / ((m+2 : ℕ) : ℝ))) / c:=by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul]
   rw [hsum,u.2.2,mul_one_div_cancel (ne_of_gt hm_pos),sub_self,zero_div,add_zero]
lemma Q4z {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  Xe u 1 zero_lt_one (Zc u)=u:=by
 apply sEx
 ext i
 simp [Xe]
lemma ZS {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) (c : ℝ)
  (hc_pos : 0< c) (hc_ge : Q8 u≤ c) :
  Q8 (Xe u c hc_pos hc_ge)=Q8 u / c:=by
 have hm_pos : (0 : ℝ)< ((m+2 : ℕ) : ℝ):=by positivity
 obtain ⟨k,_,hk⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i=>u.1 i)
 have hinf_eq :
   Finset.univ.inf' Finset.univ_nonempty (fun i=>(Xe u c hc_pos hc_ge).1 i) =
    1 / ((m+2 : ℕ) : ℝ)+(u.1 k - 1 / ((m+2 : ℕ) : ℝ)) / c:=by
  apply le_antisymm
  ·exact Finset.inf'_le (fun i=>(Xe u c hc_pos hc_ge).1 i) (fMU k)
  ·refine (Finset.le_inf'_iff _ _).mpr fun i _=>?_
   change 1 / ((m+2 : ℕ) : ℝ)+(u.1 k - 1 / ((m+2 : ℕ) : ℝ)) / c ≤
    1 / ((m+2 : ℕ) : ℝ)+(u.1 i - 1 / ((m+2 : ℕ) : ℝ)) / c
   have hki : u.1 k≤ u.1 i:=hk.symm ▸ Finset.inf'_le (fun j=>u.1 j) (fMU i)
   gcongr
 unfold Q8
 rw [hinf_eq,← hk]
 field_simp [ne_of_gt hm_pos,ne_of_gt hc_pos]
 ring
def QV {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) (hu : 0< Q8 u) :
  QJ m :=
 ⟨Xe u (Q8 u) hu le_rfl,by
  rw [← QW,ZS]
  exact div_self (ne_of_gt hu)⟩
lemma Q2d {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) (hu : u∈QJ m) :
  (QV u (by rw [(QW u).mpr hu];exact zero_lt_one)).1=u:=by
 have h1 : Q8 u=1:=(QW u).mpr hu
 apply sEx
 ext i
 simp [QV,Xe,h1]
def X4 (m : ℕ) (p : stdSimplex ℝ (Fin (m+2))×uI) :
  stdSimplex ℝ (Fin (m+2))×uI :=
 let e : ℝ:=max (Q8 p.1) ((3+(p.2 : ℝ)) / 4)
 have he_pos : 0< e:=lt_of_lt_of_le (by linarith [p.2.2.1]) (le_max_right _ _)
 (Xe p.1 e he_pos (le_max_left _ _),p.2)
lemma Q1w (m : ℕ) : Continuous (X4 m):=by
 refine cPr ?_ cS
 refine cMk (continuous_pi fun i=>?_) _
 have he_cont : Continuous (fun p : stdSimplex ℝ (Fin (m+2))×uI =>
   max (Q8 p.1) ((3+(p.2 : ℝ)) / 4)) :=
  ((Xc m).comp cF).max
   ((cK.add (cV.comp cS)).div_const 4)
 have he_ne : ∀ p : stdSimplex ℝ (Fin (m+2))×uI,
   max (Q8 p.1) ((3+(p.2 : ℝ)) / 4)≠0 :=
  fun p=>ne_of_gt (lt_of_lt_of_le (by linarith [p.2.2.1]) (le_max_right _ _))
 exact cK.add
  ((((continuous_apply i).comp (cV.comp cF)).sub cK).div
   he_cont he_ne)
def Xt (m : ℕ) (p : stdSimplex ℝ (Fin (m+2))×uI) :
  stdSimplex ℝ (Fin (m+2))×uI :=
 let d : ℝ:=max (Q8 p.1) (((p.2 : ℝ)+1) / 2)
 have hd_pos : 0< d:=lt_of_lt_of_le (by linarith [p.2.2.1]) (le_max_right _ _)
 have hd_le1 : d≤ 1:=max_le (Zc p.1) (by linarith [p.2.2.2])
 have hs_mem : ((p.2 : ℝ)+1) / d - 1∈Set.Icc (0 : ℝ) 1:=by
  constructor
  ·have h1 : d≤ (p.2 : ℝ)+1:=hd_le1.trans (by linarith [p.2.2.1])
   have h2 : 1≤ ((p.2 : ℝ)+1) / d:=(one_le_div hd_pos).mpr h1
   linarith
  ·have h1 : ((p.2 : ℝ)+1) / 2≤ d:=le_max_right _ _
   have h2 : ((p.2 : ℝ)+1) / d≤ 2:=(div_le_iff₀ hd_pos).mpr (by linarith)
   linarith
 (Xe p.1 d hd_pos (le_max_left _ _),⟨((p.2 : ℝ)+1) / d - 1,hs_mem⟩)
lemma Q26 (m : ℕ) : Continuous (Xt m):=by
 have hd_cont : Continuous (fun p : stdSimplex ℝ (Fin (m+2))×uI =>
   max (Q8 p.1) (((p.2 : ℝ)+1) / 2)) :=
  ((Xc m).comp cF).max
   (((cV.comp cS).add cK).div_const 2)
 have hd_ne : ∀ p : stdSimplex ℝ (Fin (m+2))×uI,
   max (Q8 p.1) (((p.2 : ℝ)+1) / 2)≠0 :=
  fun p=>ne_of_gt (lt_of_lt_of_le (by linarith [p.2.2.1]) (le_max_right _ _))
 refine cPr ?_ ?_
 ·refine cMk (continuous_pi fun i=>?_) _
  exact cK.add
   ((((continuous_apply i).comp (cV.comp cF)).sub cK).div
    hd_cont hd_ne)
 ·refine cMk ?_ _
  exact (((cV.comp cS).add cK).div
   hd_cont hd_ne).sub cK
lemma Q2i (m : ℕ) (p : stdSimplex ℝ (Fin (m+2))×uI) :
  (Xt m p).1∈QJ m∨(Xt m p).2=1:=by
 let d : ℝ:=max (Q8 p.1) (((p.2 : ℝ)+1) / 2)
 have hd_pos : 0< d:=lt_of_lt_of_le (by linarith [p.2.2.1]) (le_max_right _ _)
 rcases max_choice (Q8 p.1) (((p.2 : ℝ)+1) / 2) with h | h
 ·left
  rw [← QW]
  change Q8 (Xe p.1 d hd_pos (le_max_left _ _))=1
  rw [ZS]
  have h1 : d=Q8 p.1:=h
  rw [h1]
  exact div_self (ne_of_gt (h1 ▸ hd_pos))
 ·right
  apply sEx
  change ((p.2 : ℝ)+1) / d - 1=1
  have h1 : d=((p.2 : ℝ)+1) / 2:=h
  rw [h1]
  have hp : (p.2 : ℝ)+1≠0:=by linarith [p.2.2.1]
  field_simp [hp]
  ring
lemma Q1o {m : ℕ} (p : stdSimplex ℝ (Fin (m+2))×uI)
  (hp : p.1∈QJ m) : Xt m p=p:=by
 have h1 : Q8 p.1=1:=(QW p.1).mpr hp
 have hd : max (Q8 p.1) (((p.2 : ℝ)+1) / 2)=1:=by
  rw [h1]
  exact max_eq_left (by linarith [p.2.2.2])
 apply Prod.ext
 ·apply sEx;ext i;simp [Xt,Xe,hd]
 ·apply sEx;simp [Xt,hd]
lemma Q3o {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  Xt m (u,1)=(u,1):=by
 have h1 : (((1 : uI) : ℝ)+1) / 2=1:=by norm_num
 have hd : max (Q8 u) (1 : ℝ)=1:=max_eq_right (Zc u)
 apply Prod.ext
 ·apply sEx;ext i
  dsimp only [Xt,Xe]
  rw [h1,hd];simp
 ·apply sEx
  dsimp only [Xt]
  rw [h1,hd];norm_num
lemma Q3f {m : ℕ} (p : stdSimplex ℝ (Fin (m+2))×uI)
  (hp : p.1∈QJ m) : X4 m p=p:=by
 have h1 : Q8 p.1=1:=(QW p.1).mpr hp
 have he : max (Q8 p.1) ((3+(p.2 : ℝ)) / 4)=1:=by
  rw [h1]
  exact max_eq_left (by linarith [p.2.2.2])
 apply Prod.ext
 ·apply sEx;ext i;simp [X4,Xe,he]
 ·rfl
lemma Q34 {m : ℕ} (u : stdSimplex ℝ (Fin (m+2))) :
  X4 m (u,1)=(u,1):=by
 have h1 : (3+((1 : uI) : ℝ)) / 4=1:=by norm_num
 have he : max (Q8 u) (1 : ℝ)=1:=max_eq_right (Zc u)
 apply Prod.ext
 ·apply sEx;ext i
  dsimp only [X4,Xe]
  rw [h1,he];simp
 ·rfl
lemma Q10 {m : ℕ} (u : stdSimplex ℝ (Fin (m+2)))
  (hu : (3 / 4 : ℝ)≤ Q8 u) :
  X4 m (u,0)=((QV u (by linarith)).1,0):=by
 have h0 : (3+((0 : uI) : ℝ)) / 4=3 / 4:=by norm_num
 have he : max (Q8 u) (3 / 4 : ℝ)=Q8 u:=max_eq_left hu
 apply Prod.ext
 ·apply sEx;ext i
  dsimp only [X4,QV,Xe]
  rw [h0,he]
 ·rfl
end
section
def Xi (T Y X : TopCat.{u}) : SSet.{u} where
 obj n :=
  {p : C((SimplexCategory.toTop₀.obj n.unop)×X,ExpSpace T Y) ×
     C(((SimplexCategory.toTop₀.obj n.unop)×uI)×(X×T),Y) //
   ∀ u x t,(p.1 (u,x)).fn t=p.2 ((u,0),(x,t)) }
 map f:=TypeCat.ofHom fun p =>
  ⟨(p.1.1.comp ((SimplexCategory.toTop₀.map f.unop).hom.prodMap (cId X)),
   p.1.2.comp ((((SimplexCategory.toTop₀.map f.unop).hom.prodMap (cId uI))).prodMap
    (cId (X×T)))),
  fun u x t=>p.2 ((SimplexCategory.toTop₀.map f.unop) u) x t⟩
 map_id n:=by
  apply ConcreteCategory.hom_ext
  intro p
  apply sEx
  apply Prod.ext
  ·apply ContinuousMap.ext;intro ⟨u,x⟩
   change p.1.1 ((SimplexCategory.toTop₀.map (𝟙 n.unop)) u,x)=p.1.1 (u,x)
   rw [SimplexCategory.toTop₀.map_id];rfl
  ·apply ContinuousMap.ext;intro ⟨⟨u,s⟩,xt⟩
   change p.1.2 (((SimplexCategory.toTop₀.map (𝟙 n.unop)) u,s),xt)=p.1.2 ((u,s),xt)
   rw [SimplexCategory.toTop₀.map_id];rfl
 map_comp f g:=by
  apply ConcreteCategory.hom_ext
  intro p
  apply sEx
  apply Prod.ext
  ·apply ContinuousMap.ext;intro ⟨u,x⟩
   change p.1.1 ((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) u,x) =
    p.1.1 ((SimplexCategory.toTop₀.map f.unop) ((SimplexCategory.toTop₀.map g.unop) u),x)
   rw [SimplexCategory.toTop₀.map_comp];rfl
  ·apply ContinuousMap.ext;intro ⟨⟨u,s⟩,xt⟩
   change p.1.2 (((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) u,s),xt) =
    p.1.2 (((SimplexCategory.toTop₀.map f.unop) ((SimplexCategory.toTop₀.map g.unop) u),s),xt)
   rw [SimplexCategory.toTop₀.map_comp];rfl
def Q0t (T Y X : TopCat.{u}) :
  OMA.S_mo_415439.mapping X (TopCat.of (ExpSpace T Y)) ⟶ Xi T Y X where
 app n:=TypeCat.ofHom fun (g : C((SimplexCategory.toTop₀.obj n.unop)×X,TopCat.of (ExpSpace T Y))) =>
  ⟨(g,⟨fun (p : ((SimplexCategory.toTop₀.obj n.unop)×uI)×(X×T)) =>
    (g (p.1.1,p.2.1)).fn p.2.2,
   (Q52 T Y).continuous.comp
    ((g.continuous.comp ((cF.comp cF).prodMk (cF.comp cS))).prodMk
     (cS.comp cS))⟩),
  fun _ _ _=>rfl⟩
 naturality _ _ _:=by
  apply ConcreteCategory.hom_ext;intro g
  apply sEx;apply Prod.ext <;> (apply ContinuousMap.ext;intro _;rfl)
def Q3u (T Y X : TopCat.{u}) :
  Xi T Y X ⟶ OMA.S_mo_415439.mapping X (TopCat.of (ExpSpace T Y)) where
 app n:=TypeCat.ofHom fun p=>p.1.1
 naturality _ _ _:=by
  apply ConcreteCategory.hom_ext;intro p
  apply ContinuousMap.ext;intro _;rfl
def Q0i (T Y X : TopCat.{u}) :
  Xi T Y X ⟶ OMA.S_mo_415439.mapping (TopCat.of (X×T)) Y where
 app n:=TypeCat.ofHom fun p =>
  ⟨fun q=>p.1.2 ((q.1,1),q.2),
   p.1.2.continuous.comp ((cF.prodMk cK).prodMk cS)⟩
 naturality _ _ _:=by
  apply ConcreteCategory.hom_ext;intro p
  apply ContinuousMap.ext;intro _;rfl
lemma Q2x (T Y X : TopCat.{u}) :
  Q0t T Y X ≫ Q0i T Y X =
   OMA.S_mo_415439.exponentialComparison (Q52 T Y) X:=by
 ext n g
 apply ContinuousMap.ext
 intro ⟨u,⟨x,t⟩⟩
 rfl
def QH {n : SimplexCategory}
  (α : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1)).obj (Opposite.op n)) :
  C(SimplexCategory.toTop₀.obj n,uI) where
 toFun u :=
  let v : _root_.stdSimplex ℝ (Fin 2):=(SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv α)) u
  ⟨v.1 1,⟨v.2.1 1,by
   have hsum:=v.2.2
   rw [Fin.sum_univ_two] at hsum
   linarith [v.2.1 0]⟩⟩
 continuous_toFun :=
  cMk
   ((continuous_apply (1 : Fin 2)).comp
    (cV.comp (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv α)).hom.continuous))
   _
lemma Q2j (n : SimplexCategory)
  (u : _root_.stdSimplex ℝ (Fin (n.len+1))) :
  QH.{u} (SSet.stdSimplex.objEquiv.{u}.symm
   (SimplexCategory.Hom.mk (OrderHom.const (Fin (n.len+1)) (0 : Fin 2)))) u=0:=by
 apply sEx
 have h0 : (QH.{u} (SSet.stdSimplex.objEquiv.{u}.symm
   (SimplexCategory.Hom.mk (OrderHom.const (Fin (n.len+1)) (0 : Fin 2)))) u : ℝ) =
   (_root_.stdSimplex.map (fun _ : Fin (n.len+1)=>(0 : Fin 2)) u).1 (1 : Fin 2):=by
  unfold QH
  simp only [ContinuousMap.coe_mk,Equiv.apply_symm_apply]
  rfl
 rw [h0,Ql]
 simp
lemma Q2l (n : SimplexCategory)
  (u : _root_.stdSimplex ℝ (Fin (n.len+1))) :
  QH.{u} (SSet.stdSimplex.objEquiv.{u}.symm
   (SimplexCategory.Hom.mk (OrderHom.const (Fin (n.len+1)) (1 : Fin 2)))) u=1:=by
 apply sEx
 have h1 : (QH.{u} (SSet.stdSimplex.objEquiv.{u}.symm
   (SimplexCategory.Hom.mk (OrderHom.const (Fin (n.len+1)) (1 : Fin 2)))) u : ℝ) =
   (_root_.stdSimplex.map (fun _ : Fin (n.len+1)=>(1 : Fin 2)) u).1 (1 : Fin 2):=by
  unfold QH
  simp only [ContinuousMap.coe_mk,Equiv.apply_symm_apply]
  rfl
 rw [h1,Ql]
 simp [u.2.2]
lemma Q0m (T Y X : TopCat.{u}) :
  OMA.S_mo_415439.realizesEquivalence (Q0t T Y X):=by
 let A:=OMA.S_mo_415439.mapping X (TopCat.of (ExpSpace T Y))
 let P:=Xi T Y X
 let pfst : P ⨯ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ P:=prod.fst
 let psnd : P ⨯ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶
   SSet.stdSimplex.obj (SimplexCategory.mk 1):=prod.snd
 let H₁ : A ⨯ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ A:=prod.fst
 have h₁₀ : Qr A 0 ≫ H₁=Q0t T Y X ≫ Q3u T Y X:=by
  have hcomp : Qr A 0 ≫ H₁=𝟙 A:=prod.lift_fst (𝟙 A) (Qz A 0)
  rw [hcomp]
  ext n g;apply ContinuousMap.ext;intro _;rfl
 have h₁₁ : Qr A 1 ≫ H₁=𝟙 A:=prod.lift_fst (𝟙 A) (Qz A 1)
 let H₂ : P ⨯ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ P:={
  app:=fun n=>TypeCat.ofHom fun q =>
   let p : P.obj n:=pfst.app n q
   let α : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj n:=psnd.app n q
   ⟨(p.1.1,
    ⟨fun r=>p.1.2 ((r.1.1,(QH α r.1.1)*r.1.2),r.2),
     p.1.2.continuous.comp
      (((cF.comp cF).prodMk
       (((QH α).continuous.comp (cF.comp cF)).mul
        (cS.comp cF))).prodMk
       cS)⟩),
   fun u x t=>by
    change (p.1.1 (u,x)).fn t=p.1.2 ((u,(QH α u)*(0 : uI)),(x,t))
    have h0 : (QH α u)*(0 : uI)=0:=by
     apply sEx;change (QH α u : ℝ)*0=0;ring
    rw [h0]
    exact p.2 u x t⟩
  naturality:=fun m n f=>by
   apply ConcreteCategory.hom_ext
   intro q
   apply sEx
   apply Prod.ext
   ·apply ContinuousMap.ext;intro ⟨u,x⟩
    change (pfst.app n (((P ⨯ _).map f) q)).1.1 (u,x) =
     (pfst.app m q).1.1 ((SimplexCategory.toTop₀.map f.unop) u,x)
    have h1 : pfst.app n (((P ⨯ _).map f) q)=P.map f (pfst.app m q) :=
     cA (fun g=>g q) (pfst.naturality f)
    rw [h1];rfl
   ·apply ContinuousMap.ext;intro ⟨⟨u,s⟩,xt⟩
    have hnat1 : pfst.app n (((P ⨯ _).map f) q)=P.map f (pfst.app m q) :=
     cA (fun g=>g q) (pfst.naturality f)
    have hnat2 : psnd.app n (((P ⨯ _).map f) q) =
      (SSet.stdSimplex.obj (SimplexCategory.mk 1)).map f (psnd.app m q) :=
     cA (fun g=>g q) (psnd.naturality f)
    change (pfst.app n (((P ⨯ _).map f) q)).1.2
      ((u,QH (psnd.app n (((P ⨯ _).map f) q)) u*s),xt) =
     (pfst.app m q).1.2
      (((SimplexCategory.toTop₀.map f.unop) u,
       QH (psnd.app m q) ((SimplexCategory.toTop₀.map f.unop) u)*s),xt)
    rw [hnat1,hnat2]
    have heval : QH ((SSet.stdSimplex.obj (SimplexCategory.mk 1)).map f (psnd.app m q)) u =
      QH (psnd.app m q) ((SimplexCategory.toTop₀.map f.unop) u):=by
     apply sEx
     change ((SimplexCategory.toTop₀.map (f.unop ≫ SSet.stdSimplex.objEquiv (psnd.app m q))) u).1 1 =
      ((SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv (psnd.app m q)))
       ((SimplexCategory.toTop₀.map f.unop) u)).1 1
     rw [SimplexCategory.toTop₀.map_comp];rfl
    rw [heval];rfl
 }
 have h₂₀ : Qr P 0 ≫ H₂=Q3u T Y X ≫ Q0t T Y X:=by
  ext n p
  apply sEx
  apply Prod.ext
  ·apply ContinuousMap.ext;intro ⟨u,x⟩
   have h1 : pfst.app n ((Qr P 0).app n p)=p :=
    cA (fun η=>η.app n p) (prod.lift_fst (𝟙 P) (Qz P 0))
   change (pfst.app n ((Qr P 0).app n p)).1.1 (u,x)=p.1.1 (u,x)
   rw [h1]
  ·apply ContinuousMap.ext;intro ⟨⟨u,s⟩,⟨x,t⟩⟩
   have h1 : pfst.app n ((Qr P 0).app n p)=p :=
    cA (fun η=>η.app n p) (prod.lift_fst (𝟙 P) (Qz P 0))
   have h2 : psnd.app n ((Qr P 0).app n p)=(Qz P 0).app n p :=
    cA (fun η=>η.app n p) (prod.lift_snd (𝟙 P) (Qz P 0))
   change (pfst.app n ((Qr P 0).app n p)).1.2
     ((u,QH (psnd.app n ((Qr P 0).app n p)) u*s),(x,t)) =
    (p.1.1 (u,x)).fn t
   rw [h1,h2]
   have hz : QH.{u} ((Qz P 0).app n p) u=0:=Q2j.{u} n.unop u
   rw [hz]
   have h0 : (0 : uI)*s=0:=by
    apply sEx;change (0 : ℝ)*(s : ℝ)=0;ring
   rw [h0]
   exact (p.2 u x t).symm
 have h₂₁ : Qr P 1 ≫ H₂=𝟙 P:=by
  ext n p
  apply sEx
  apply Prod.ext
  ·apply ContinuousMap.ext;intro ⟨u,x⟩
   have h1 : pfst.app n ((Qr P 1).app n p)=p :=
    cA (fun η=>η.app n p) (prod.lift_fst (𝟙 P) (Qz P 1))
   change (pfst.app n ((Qr P 1).app n p)).1.1 (u,x)=p.1.1 (u,x)
   rw [h1]
  ·apply ContinuousMap.ext;intro ⟨⟨u,s⟩,xt⟩
   have h1 : pfst.app n ((Qr P 1).app n p)=p :=
    cA (fun η=>η.app n p) (prod.lift_fst (𝟙 P) (Qz P 1))
   have h2 : psnd.app n ((Qr P 1).app n p)=(Qz P 1).app n p :=
    cA (fun η=>η.app n p) (prod.lift_snd (𝟙 P) (Qz P 1))
   change (pfst.app n ((Qr P 1).app n p)).1.2
     ((u,QH (psnd.app n ((Qr P 1).app n p)) u*s),xt) =
    p.1.2 ((u,s),xt)
   rw [h1,h2]
   have ho : QH.{u} ((Qz P 1).app n p) u=1:=Q2l.{u} n.unop u
   rw [ho]
   have h1s : (1 : uI)*s=s:=by
    apply sEx;change (1 : ℝ)*(s : ℝ)=(s : ℝ);ring
   rw [h1s]
 exact Xr (Q0t T Y X) (Q3u T Y X)
  H₁ h₁₀ h₁₁ H₂ h₂₀ h₂₁
lemma Q1u {m : ℕ} {d : SimplexCategoryᵒᵖ}
  (x : ((SSet.boundary (m+1)).toSSet).obj d) :
  ∃ (k : Fin (m+2)) (α : d.unop ⟶ SimplexCategory.mk m),
   (SSet.boundary.ι k).app d (SSet.stdSimplex.objEquiv.symm α)=x:=by
 have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom:=x.2
 simp only [Function.Surjective,not_forall] at hnsurj
 obtain ⟨k,hk⟩:=hnsurj
 have hfac : ∀ i : Fin (d.unop.len+1),∃ j : Fin (m+1),
   Fin.succAbove k j=(SSet.stdSimplex.objEquiv x.1).toOrderHom i:=by
  intro i
  exact Fin.exists_succAbove_eq (fun h=>hk ⟨i,h⟩)
 choose g hg using hfac
 have hg_mono : Monotone g:=by
  intro a b hab
  have h1 : Fin.succAbove k (g a)≤ Fin.succAbove k (g b):=by
   rw [hg a,hg b]
   exact (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab
  exact (Fin.succAbove_le_succAbove_iff).mp h1
 let α : d.unop ⟶ SimplexCategory.mk m:=SimplexCategory.Hom.mk ⟨g,hg_mono⟩
 refine ⟨k,α,?_⟩
 apply sEx
 apply SSet.stdSimplex.objEquiv.injective
 ext i
 exact cA Fin.val (hg i)
lemma Xx {α β : Type*} [tSp α]
  [tSp β] {ι : Type*} [Finite ι] (S : ι→ Set α) (f : α→ β)
  (hclosed : ∀ i,IsClosed (S i)) (hcov : ∀ a,∃ i,a∈S i)
  (hcont : ∀ i,ContinuousOn f (S i)) : Continuous f:=by
 rw [continuous_iff_isClosed]
 intro C hC
 have heq : f ⁻¹' C=⋃ i : ι,(f ⁻¹' C∩S i):=by
  ext a
  simp only [sIU,sIn]
  exact ⟨fun ha=>let ⟨i,hi⟩:=hcov a;⟨i,ha,hi⟩,fun ⟨_,ha,_⟩=>ha⟩
 rw [heq]
 refine isClosed_iUnion_of_finite fun i=>?_
 have hsub : IsClosed ((Subtype.val : S i→ α) ⁻¹' (f ⁻¹' C)) :=
  hC.preimage ((cDR.mp (hcont i)))
 have himg:=(hclosed i).isClosedEmbedding_subtypeVal.isClosedMap _ hsub
 convert himg using 1
 ext a
 simp only [sIn,sPe,sIm,Subtype.exists]
 exact ⟨fun ⟨haC,haS⟩=>⟨a,haS,haC,rfl⟩,fun ⟨b,hbS,hbC,hba⟩=>hba ▸ ⟨hbC,hbS⟩⟩
lemma Q0a (T Y X : TopCat.{u}) (n : ℕ) :
  HasLiftingProperty (SSet.boundary n).ι (Q0i T Y X):=by
 refine ⟨fun {top bot} sq=>⟨⟨?_⟩⟩⟩
 cases n with
 | zero =>
  let h : C((SimplexCategory.toTop₀.obj (SimplexCategory.mk 0))×(X×T),Y) :=
   SSet.yonedaEquiv bot
  let G : C((SimplexCategory.toTop₀.obj (SimplexCategory.mk 0))×X,ExpSpace T Y) :=
   Q4i (⟨fun p=>h (p.1.1,(p.1.2,p.2)),
    h.continuous.comp ((cF.comp cF).prodMk
     ((cS.comp cF).prodMk cS))⟩)
  let K : C(((SimplexCategory.toTop₀.obj (SimplexCategory.mk 0))×uI)×(X×T),Y) :=
   ⟨fun p=>h (p.1.1,p.2),h.continuous.comp ((cF.comp cF).prodMk cS)⟩
  let pLift : (Xi T Y X).obj (Opposite.op (SimplexCategory.mk 0)) :=
   ⟨(G,K),fun _ _ _=>rfl⟩
  refine ⟨SSet.yonedaEquiv.symm pLift,?_,?_⟩
  ·ext
  ·apply SSet.yonedaEquiv.injective
   rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
   apply ContinuousMap.ext
   intro ⟨u,xt⟩
   rfl
 | succ m =>
  let h : C((SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×(X×T),Y) :=
   SSet.yonedaEquiv bot
  let faceData (k : Fin (m+2)) :
    (Xi T Y X).obj (Opposite.op (SimplexCategory.mk m)) :=
   SSet.yonedaEquiv (SSet.boundary.ι k ≫ top)
  have hface_compat : ∀ (j k : Fin (m+2)) (u : stdSimplex ℝ (Fin (m+2)))
    (hj : u∈XW m j) (hk : u∈XW m k),
    (∀ x : X,(faceData j).1.1 (X0 j ⟨u,hj⟩,x)=(faceData k).1.1 (X0 k ⟨u,hk⟩,x)) ∧
    (∀ (s : uI) (xt : X×T),
     (faceData j).1.2 ((X0 j ⟨u,hj⟩,s),xt)=(faceData k).1.2 ((X0 k ⟨u,hk⟩,s),xt)):=by
   suffices hlt : ∀ (j k : Fin (m+2)),j< k→ ∀ (u : stdSimplex ℝ (Fin (m+2)))
     (hj : u∈XW m j) (hk : u∈XW m k),
     (∀ x : X,(faceData j).1.1 (X0 j ⟨u,hj⟩,x)=(faceData k).1.1 (X0 k ⟨u,hk⟩,x)) ∧
     (∀ (s : uI) (xt : X×T),
      (faceData j).1.2 ((X0 j ⟨u,hj⟩,s),xt)=(faceData k).1.2 ((X0 k ⟨u,hk⟩,s),xt)) by
    intro j k u hj hk
    rcases lt_trichotomy j k with h1 | rfl | h1
    ·exact hlt j k h1 u hj hk
    ·exact ⟨fun _=>rfl,fun _ _=>rfl⟩
    ·have hsym:=hlt k j h1 u hk hj
     exact ⟨fun x=>(hsym.1 x).symm,fun s xt=>(hsym.2 s xt).symm⟩
   intro j k hjk u hj hk
   have hjk_val : j.val< k.val:=hjk
   have hj_lt:=j.isLt
   have hk_lt:=k.isLt
   cases m with
   | zero =>
    exfalso
    have hj0 : j=0:=Fin.ext (by change j.val=0;omega)
    have hk1 : k=1:=Fin.ext (by change k.val=1;omega)
    subst hj0;subst hk1
    have hsum:=u.2.2
    rw [Fin.sum_univ_two] at hsum
    have : u.1 0=0:=hj
    have : u.1 1=0:=hk
    linarith
   | succ m' =>
    let j' : Fin (m'+2):=⟨j.val,by omega⟩
    let k' : Fin (m'+2):=⟨k.val - 1,by omega⟩
    have hsucc_j : Fin.succAbove k j'=j:=by
     apply Fin.ext
     have hlt' : j'.castSucc< k:=hjk
     rw [Fin.succAbove_of_castSucc_lt k j' hlt']
     rfl
    have hsucc_k : Fin.succAbove j k'=k:=by
     apply Fin.ext
     have hle' : j≤ k'.castSucc:=by show j.val≤ k.val - 1;omega
     rw [Fin.succAbove_of_le_castSucc j k' hle']
     show k.val - 1+1=k.val;omega
    have hfac_u_j : X0 j ⟨u,hj⟩∈XW m' k':=by
     change u.1 (Fin.succAbove j k')=0
     rw [hsucc_k];exact hk
    have hfac_u_k : X0 k ⟨u,hk⟩∈XW m' j':=by
     change u.1 (Fin.succAbove k j')=0
     rw [hsucc_j];exact hj
    let v : stdSimplex ℝ (Fin (m'+1)):=X0 k' ⟨X0 j ⟨u,hj⟩,hfac_u_j⟩
    have hv_eq : X0 j' ⟨X0 k ⟨u,hk⟩,hfac_u_k⟩=v:=by
     apply sEx;ext i
     change u.1 (Fin.succAbove k (Fin.succAbove j' i)) =
      u.1 (Fin.succAbove j (Fin.succAbove k' i))
     have hcomm:=SimplexCategory.δ_comp_δ (n:=m') (i:=j') (j:=k')
      (by show j.val≤ k.val - 1;omega)
     have hpt:=cA (fun f : SimplexCategory.mk m' ⟶ SimplexCategory.mk (m'+2) =>
      f.toOrderHom i) hcomm
     have hjk1 : j'.castSucc=j:=Fin.ext rfl
     have hk1 : k'.succ=k:=Fin.ext (by show k.val - 1+1=k.val;omega)
     rw [hjk1,hk1] at hpt
     exact cA u.1 hpt
    have hδ_comm :
      SSet.stdSimplex.map (SimplexCategory.δ k') ≫ SSet.boundary.ι j =
      SSet.stdSimplex.map (SimplexCategory.δ j') ≫ SSet.boundary.ι k:=by
     have : Mono (SSet.boundary (m'+2)).ι:=inferInstance
     rw [← cancel_mono (SSet.boundary (m'+2)).ι,Category.assoc,Category.assoc]
     change SSet.stdSimplex.map (SimplexCategory.δ k') ≫ SSet.stdSimplex.map (SimplexCategory.δ j) =
      SSet.stdSimplex.map (SimplexCategory.δ j') ≫ SSet.stdSimplex.map (SimplexCategory.δ k)
     rw [← SSet.stdSimplex.map_comp,← SSet.stdSimplex.map_comp]
     congr 1
     have hcomm:=SimplexCategory.δ_comp_δ (n:=m') (i:=j') (j:=k')
      (by show j.val≤ k.val - 1;omega)
     have hjk1 : j'.castSucc=j:=Fin.ext rfl
     have hk1 : k'.succ=k:=Fin.ext (by show k.val - 1+1=k.val;omega)
     simpa [hjk1,hk1] using hcomm.symm
    have htop_eq :
      (Xi T Y X).map (SimplexCategory.δ k').op (faceData j) =
      (Xi T Y X).map (SimplexCategory.δ j').op (faceData k):=by
     dsimp only [faceData]
     rw [SSet.yonedaEquiv_naturality,SSet.yonedaEquiv_naturality,
      ← Category.assoc,← Category.assoc,hδ_comm]
    have hj_inv:=XO k' ⟨X0 j ⟨u,hj⟩,hfac_u_j⟩
    have hk_inv:=XO j' ⟨X0 k ⟨u,hk⟩,hfac_u_k⟩
    rw [hv_eq] at hk_inv
    constructor
    ·intro x
     have h1:=cA (fun p : (Xi T Y X).obj (Opposite.op (SimplexCategory.mk m')) =>
      p.1.1 (v,x)) htop_eq
     change (faceData j).1.1 (stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ k')) v,x) =
      (faceData k).1.1 (stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ j')) v,x) at h1
     rwa [hj_inv,hk_inv] at h1
    ·intro s xt
     have h1:=cA (fun p : (Xi T Y X).obj (Opposite.op (SimplexCategory.mk m')) =>
      p.1.2 ((v,s),xt)) htop_eq
     change (faceData j).1.2 ((stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ k')) v,s),xt) =
      (faceData k).1.2 ((stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ j')) v,s),xt) at h1
     rwa [hj_inv,hk_inv] at h1
  let gBdFun : QJ m×X→ ExpSpace T Y:=fun p =>
   let k:=p.1.2.choose
   (faceData k).1.1 (X0 k ⟨p.1.1,p.1.2.choose_spec⟩,p.2)
  have hgBd_eq : ∀ (k : Fin (m+2)) (u : stdSimplex ℝ (Fin (m+2))) (hu : u∈XW m k) (x : X),
    gBdFun (⟨u,⟨k,hu⟩⟩,x)=(faceData k).1.1 (X0 k ⟨u,hu⟩,x):=by
   intro k u hu x
   exact (hface_compat _ k u _ hu).1 x
  have hgBd_cont : Continuous gBdFun:=by
   refine Xx
    (fun k : Fin (m+2)=>{ p : QJ m×X | p.1.1∈XW m k }) gBdFun ?_ ?_ ?_
   ·intro k
    exact (Q0b m k).preimage (cV.comp cF)
   ·intro p;exact p.1.2
   ·intro k
    rw [cDR]
    let S : Set (QJ m×X):={ p | p.1.1∈XW m k }
    have hcont_k : Continuous (fun q : S=>(faceData k).1.1 (X0 k ⟨q.1.1.1,q.2⟩,q.1.2)) :=
     (faceData k).1.1.continuous.comp
      (((Q0w k).comp
       ((cV.comp (cF.comp cV)).subtype_mk
        (fun q : S=>q.2))).prodMk
       (cS.comp cV))
    have heq : S.domRestrict gBdFun =
      fun q : S=>(faceData k).1.1 (X0 k ⟨q.1.1.1,q.2⟩,q.1.2):=by
     ext ⟨⟨⟨u,hu⟩,x⟩,huk⟩
     exact hgBd_eq k u huk x
    exact heq ▸ hcont_k
  let gBd : C(QJ m×X,ExpSpace T Y):=⟨gBdFun,hgBd_cont⟩
  let KBdFun : (QJ m×uI)×(X×T)→ Y:=fun p =>
   let k:=p.1.1.2.choose
   (faceData k).1.2 ((X0 k ⟨p.1.1.1,p.1.1.2.choose_spec⟩,p.1.2),p.2)
  have hKBd_eq : ∀ (k : Fin (m+2)) (u : stdSimplex ℝ (Fin (m+2))) (hu : u∈XW m k)
    (s : uI) (xt : X×T),
    KBdFun ((⟨u,⟨k,hu⟩⟩,s),xt)=(faceData k).1.2 ((X0 k ⟨u,hu⟩,s),xt):=by
   intro k u hu s xt
   exact (hface_compat _ k u _ hu).2 s xt
  have hKBd_cont : Continuous KBdFun:=by
   refine Xx
    (fun k : Fin (m+2)=>{ p : (QJ m×uI)×(X×T) | p.1.1.1∈XW m k })
    KBdFun ?_ ?_ ?_
   ·intro k
    exact (Q0b m k).preimage
     (cV.comp (cF.comp cF))
   ·intro p;exact p.1.1.2
   ·intro k
    rw [cDR]
    let S : Set ((QJ m×uI)×(X×T)):={ p | p.1.1.1∈XW m k }
    have hcont_k : Continuous (fun q : S=>(faceData k).1.2 ((X0 k ⟨q.1.1.1.1,q.2⟩,q.1.1.2),q.1.2)) :=
     (faceData k).1.2.continuous.comp
      ((((Q0w k).comp
        ((cV.comp (cF.comp (cF.comp cV))).subtype_mk
         (fun q : S=>q.2))).prodMk
       (cS.comp (cF.comp cV))).prodMk
       (cS.comp cV))
    have heq : S.domRestrict KBdFun =
      fun q : S=>(faceData k).1.2 ((X0 k ⟨q.1.1.1.1,q.2⟩,q.1.1.2),q.1.2):=by
     ext ⟨⟨⟨⟨u,hu⟩,s⟩,xt⟩,huk⟩
     exact hKBd_eq k u huk s xt
    exact heq ▸ hcont_k
  have hKBd_one : ∀ (u : QJ m) (xt : X×T),KBdFun ((u,1),xt)=h (u.1,xt):=by
   intro ⟨u,⟨k,hu⟩⟩ xt
   rw [hKBd_eq k u hu 1 xt]
   have hsq_k : (SSet.boundary.ι k ≫ top) ≫ Q0i T Y X =
     SSet.stdSimplex.map (SimplexCategory.δ k) ≫ bot:=by
    rw [Category.assoc,sq.w,← Category.assoc]
    rfl
   have hy_k:=cA SSet.yonedaEquiv hsq_k
   rw [SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_naturality] at hy_k
   have hpt:=ContinuousMap.congr_fun hy_k (X0 k ⟨u,hu⟩,xt)
   change (faceData k).1.2 ((X0 k ⟨u,hu⟩,1),xt) =
    h (stdSimplex.map (ConcreteCategory.hom (SimplexCategory.δ k)) (X0 k ⟨u,hu⟩),xt) at hpt
   rwa [XO k ⟨u,hu⟩] at hpt
  have hKBd_zero : ∀ (u : QJ m) (x : X) (t : T),
    KBdFun ((u,0),(x,t))=(gBd (u,x)).fn t:=by
   intro ⟨u,⟨k,hu⟩⟩ x t
   rw [hKBd_eq k u hu 0 (x,t)]
   change (faceData k).1.2 ((X0 k ⟨u,hu⟩,0),(x,t))=(gBdFun (⟨u,⟨k,hu⟩⟩,x)).fn t
   rw [hgBd_eq k u hu x]
   exact ((faceData k).2 (X0 k ⟨u,hu⟩) x t).symm
  let boxSet : Set (stdSimplex ℝ (Fin (m+2))×uI) :=
   {p | p.1∈QJ m∨p.2=1 }
  let KBoxFun : boxSet×(X×T)→ Y:=fun q =>
   open Classical in
   if hb : q.1.1.1∈QJ m then KBdFun ((⟨q.1.1.1,hb⟩,q.1.1.2),q.2)
   else h (q.1.1.1,q.2)
  have hKBox_bd : ∀ (u : QJ m) (s : uI) (xt : X×T) (hp : (u.1,s)∈boxSet),
    KBoxFun (⟨(u.1,s),hp⟩,xt)=KBdFun ((u,s),xt):=by
   intro u s xt hp
   dsimp only [KBoxFun]
   rw [dif_pos u.2]
  have hKBox_one : ∀ (u : stdSimplex ℝ (Fin (m+2))) (xt : X×T) (hp : (u,1)∈boxSet),
    KBoxFun (⟨(u,1),hp⟩,xt)=h (u,xt):=by
   intro u xt hp
   dsimp only [KBoxFun]
   by_cases hb : u∈QJ m
   ·rw [dif_pos hb];exact hKBd_one ⟨u,hb⟩ xt
   ·rw [dif_neg hb]
  have hKBox_cont : Continuous KBoxFun:=by
   refine Xx
    (ι:=Bool)
    (fun b=>if b then { q : boxSet×(X×T) | q.1.1.1∈QJ m }
         else { q : boxSet×(X×T) | q.1.1.2=1 })
    KBoxFun ?_ ?_ ?_
   ·intro b;cases b
    ·exact isClosed_eq (cS.comp (cV.comp cF)) cK
    ·exact (Q33 m).preimage (cF.comp (cV.comp cF))
   ·intro q
    rcases q.1.2 with hb | h1
    ·exact ⟨true,hb⟩
    ·exact ⟨false,h1⟩
   ·intro b;cases b
    ·rw [cDR]
     let S : Set (boxSet×(X×T)):={ q | q.1.1.2=1 }
     have hcont_1 : Continuous (fun r : S=>h (r.1.1.1.1,r.1.2)) :=
      h.continuous.comp
       ((cF.comp (cV.comp (cF.comp cV))).prodMk
        (cS.comp cV))
     have heq : S.domRestrict KBoxFun=fun r : S=>h (r.1.1.1.1,r.1.2):=by
      ext ⟨⟨⟨⟨u,s⟩,hbox⟩,xt⟩,hs1⟩
      change KBoxFun (⟨(u,s),hbox⟩,xt)=h (u,xt)
      have hs : s=1:=hs1
      subst hs
      exact hKBox_one u xt hbox
     exact heq ▸ hcont_1
    ·rw [cDR]
     let S : Set (boxSet×(X×T)):={ q | q.1.1.1∈QJ m }
     have hcont_bd : Continuous (fun r : S=>KBdFun ((⟨r.1.1.1.1,r.2⟩,r.1.1.1.2),r.1.2)) :=
      hKBd_cont.comp
       ((((cF.comp (cV.comp (cF.comp cV))).subtype_mk
         (fun r : S=>r.2)).prodMk
        (cS.comp (cV.comp (cF.comp cV)))).prodMk
        (cS.comp cV))
     have heq : S.domRestrict KBoxFun=fun r : S=>KBdFun ((⟨r.1.1.1.1,r.2⟩,r.1.1.1.2),r.1.2):=by
      ext ⟨⟨⟨⟨u,s⟩,hbox⟩,xt⟩,hbd⟩
      exact hKBox_bd ⟨u,hbd⟩ s xt hbox
     exact heq ▸ hcont_bd
  let retMap : stdSimplex ℝ (Fin (m+2))×uI→ boxSet :=
   fun p=>⟨Xt m (X4 m p),Q2i m (X4 m p)⟩
  have hret_cont : Continuous retMap :=
   ((Q26 m).comp (Q1w m)).subtype_mk _
  let K : C(((SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×uI)×(X×T),Y) :=
   ⟨fun p=>KBoxFun (retMap p.1,p.2),
    hKBox_cont.comp ((hret_cont.comp cF).prodMk cS)⟩
  let K0 : C(((SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×X)×T,Y) :=
   ⟨fun p=>K ((p.1.1,0),(p.1.2,p.2)),
    K.continuous.comp
     ((((cF.comp cF).prodMk cK)).prodMk
      ((cS.comp cF).prodMk cS))⟩
  let G_in : C((SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×X,ExpSpace T Y) :=
   Q4i K0
  have hG_collar_fn : ∀ (u : stdSimplex ℝ (Fin (m+2))) (hu : (3 / 4 : ℝ)≤ Q8 u) (x : X),
    (gBd (QV u (by linarith),x)).fn=(G_in (u,x)).fn:=by
   intro u hu x
   apply ContinuousMap.ext
   intro t
   change (gBd (QV u (by linarith),x)).fn t=K ((u,0),(x,t))
   have hc : X4 m (u,0)=((QV u (by linarith)).1,0) :=
    Q10 u hu
   have hb : Xt m (X4 m (u,0))=((QV u (by linarith)).1,0):=by
    rw [hc]
    exact Q1o _ (QV u (by linarith)).2
   change (gBd (QV u (by linarith),x)).fn t =
    KBoxFun (⟨Xt m (X4 m (u,0)),_⟩,(x,t))
   have hbox : (⟨Xt m (X4 m (u,0)),Q2i m (X4 m (u,0))⟩ : boxSet) =
     ⟨((QV u (by linarith)).1,0),Or.inl (QV u (by linarith)).2⟩ :=
    sEx hb
   rw [hbox,hKBox_bd,hKBd_zero]
  let GFun : (SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×X→ ExpSpace T Y:=fun p =>
   if hgt : (7 / 8 : ℝ)< Q8 p.1 then
    gBd (QV p.1 (by linarith),p.2)
   else if heq : Q8 p.1=(7 / 8 : ℝ) then
    Q4v (gBd (QV p.1 (by linarith),p.2)) (G_in p)
     (hG_collar_fn p.1 (by linarith) p.2)
   else G_in p
  have hG_cont : Continuous GFun:=by
   rw [continuous_generateFrom_iff]
   rintro _ ⟨⟨W,V⟩,rfl⟩
   rw [isOpen_iff_mem_nhds]
   intro ⟨u,x⟩ hmem
   change (W,V)∈(GFun (u,x)).nbhds at hmem
   let U_collar : Set (stdSimplex ℝ (Fin (m+2))×X) :=
    {p | (3 / 4 : ℝ)< Q8 p.1 }
   have hU_collar_open : IsOpen U_collar :=
    isOpen_lt continuous_const ((Xc m).comp cF)
   have hrad_cont : Continuous (fun q : U_collar =>
     (QV q.1.1 (by have:=q.2;change (3 / 4 : ℝ)< Q8 q.1.1 at this;linarith),q.1.2)):=by
    refine cPr ?_ (cS.comp cV)
    refine cMk (cMk (continuous_pi fun i=>?_) _) _
    have hne : ∀ q : U_collar,Q8 q.1.1≠0:=fun q=>by
     have:=q.2;change (3 / 4 : ℝ)< Q8 q.1.1 at this;linarith
    exact cK.add
     ((((continuous_apply i).comp (cV.comp (cF.comp cV))).sub
      cK).div ((Xc m).comp (cF.comp cV)) hne)
   let S_out : Set (stdSimplex ℝ (Fin (m+2))×X) :=
    {p | ∃ hp : (3 / 4 : ℝ)< Q8 p.1,
     (W,V)∈(gBd (QV p.1 (by linarith),p.2)).nbhds }
   have hS_out_open : IsOpen S_out:=by
    have hpre : IsOpen ((fun q : U_collar =>
      gBd (QV q.1.1 (by have:=q.2;change (3 / 4 : ℝ)< Q8 q.1.1 at this;linarith),q.1.2)) ⁻¹'
      {e : ExpSpace T Y | (W,V)∈e.nbhds }) :=
     (Q0n W V).preimage (gBd.continuous.comp hrad_cont)
    have himg:=hU_collar_open.isOpenMap_subtype_val _ hpre
    convert himg using 1
    ext p
    simp only [S_out,Set.mem_ofPred_eq,sIm,sPe,Subtype.exists]
    exact ⟨fun ⟨hp,h⟩=>⟨p,hp,h,rfl⟩,fun ⟨q,hq,h,hqp⟩=>hqp ▸ ⟨hq,h⟩⟩
   let S_in : Set (stdSimplex ℝ (Fin (m+2))×X) :=
    G_in ⁻¹' { e : ExpSpace T Y | (W,V)∈e.nbhds }
   have hS_in_open : IsOpen S_in:=(Q0n W V).preimage G_in.continuous
   rcases lt_trichotomy (7 / 8 : ℝ) (Q8 u) with hgt | heq | hlt
   ·have hmem_out : (u,x)∈S_out∩{ p | (7 / 8 : ℝ)< Q8 p.1 }:=by
     refine ⟨⟨by linarith,?_⟩,hgt⟩
     simpa [GFun,hgt] using hmem
    have hopen : IsOpen (S_out∩{ p | (7 / 8 : ℝ)< Q8 p.1 }) :=
     hS_out_open.inter (isOpen_lt continuous_const ((Xc m).comp cF))
    refine Filter.mem_of_superset (hopen.mem_nhds hmem_out) ?_
    rintro ⟨u',x'⟩ ⟨⟨_,h1⟩,h2⟩
    have h2' : (7 / 8 : ℝ)< Q8 u':=h2
    change (W,V)∈(GFun (u',x')).nbhds
    dsimp only [GFun]
    rw [dif_pos h2']
    exact h1
   ·have heq' : Q8 u=7 / 8:=heq.symm
    have hmem_both : (u,x)∈S_out∩S_in:=by
     have hm' : (W,V)∈(gBd (QV u (by linarith),x)).nbhds ∧
       (W,V)∈(G_in (u,x)).nbhds:=by
      have hnot : ¬ (7 / 8 : ℝ)< Q8 u:=by linarith
      simpa [GFun,hnot,heq',Q4v] using hmem
     exact ⟨⟨by linarith,hm'.1⟩,hm'.2⟩
    refine Filter.mem_of_superset ((hS_out_open.inter hS_in_open).mem_nhds hmem_both) ?_
    rintro ⟨u',x'⟩ ⟨⟨_,h1⟩,h2⟩
    change (W,V)∈(GFun (u',x')).nbhds
    unfold GFun
    split_ifs with hgt' heq''
    ·exact h1
    ·exact ⟨h1,h2⟩
    ·exact h2
   ·have hmem_in : (u,x)∈S_in∩{ p | Q8 p.1< (7 / 8 : ℝ) }:=by
     refine ⟨?_,hlt⟩
     have hnot1 : ¬ (7 / 8 : ℝ)< Q8 u:=by linarith
     have hnot2 : Q8 u≠(7 / 8 : ℝ):=ne_of_lt hlt
     dsimp only [GFun] at hmem
     rw [dif_neg hnot1,dif_neg hnot2] at hmem
     exact hmem
    have hopen : IsOpen (S_in∩{ p | Q8 p.1< (7 / 8 : ℝ) }) :=
     hS_in_open.inter (isOpen_lt ((Xc m).comp cF) cK)
    refine Filter.mem_of_superset (hopen.mem_nhds hmem_in) ?_
    rintro ⟨u',x'⟩ ⟨h1,h2⟩
    have h2' : Q8 u'< (7 / 8 : ℝ):=h2
    change (W,V)∈(GFun (u',x')).nbhds
    have hnot1 : ¬ (7 / 8 : ℝ)< Q8 u':=by linarith
    have hnot2 : Q8 u'≠(7 / 8 : ℝ):=ne_of_lt h2'
    dsimp only [GFun]
    rw [dif_neg hnot1,dif_neg hnot2]
    exact h1
  let G : C((SimplexCategory.toTop₀.obj (SimplexCategory.mk (m+1)))×X,ExpSpace T Y) :=
   ⟨GFun,hG_cont⟩
  have hGK : ∀ u x t,(G (u,x)).fn t=K ((u,0),(x,t)):=by
   intro u x t
   change (GFun (u,x)).fn t=K ((u,0),(x,t))
   unfold GFun
   split_ifs with hgt heq
   ·rw [hG_collar_fn u (by linarith) x];rfl
   ·change (gBd (QV u (by linarith),x)).fn t=K ((u,0),(x,t))
    rw [hG_collar_fn u (by linarith) x];rfl
   ·rfl
  let pLift : (Xi T Y X).obj (Opposite.op (SimplexCategory.mk (m+1))) :=
   ⟨(G,K),hGK⟩
  refine ⟨SSet.yonedaEquiv.symm pLift,?_,?_⟩
  ·have hface_eq : ∀ k : Fin (m+2),
     SSet.boundary.ι k ≫ (SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm pLift =
      SSet.boundary.ι k ≫ top:=by
    intro k
    apply SSet.yonedaEquiv.injective
    have hlhs : SSet.yonedaEquiv (SSet.boundary.ι k ≫ (SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm pLift) =
      (Xi T Y X).map (SimplexCategory.δ k).op pLift:=by
     have : SSet.boundary.ι k ≫ (SSet.boundary (m+1)).ι =
       SSet.stdSimplex.map (SimplexCategory.δ k):=rfl
     rw [← Category.assoc,this,← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply]
    rw [hlhs]
    change (Xi T Y X).map (SimplexCategory.δ k).op pLift=faceData k
    apply sEx
    apply Prod.ext
    ·apply ContinuousMap.ext
     intro ⟨(v : _root_.stdSimplex ℝ (Fin (m+1))),x⟩
     let u : stdSimplex ℝ (Fin (m+2)) :=
      _root_.stdSimplex.map (Fin.succAbove k) v
     have hu_face : u∈XW m k:=by
      change (_root_.stdSimplex.map (Fin.succAbove k) v).1 k=0
      rw [Ql]
      simp [Fin.succAbove_ne]
     have hu_bd : u∈QJ m:=⟨k,hu_face⟩
     have hgauge : Q8 u=1:=(QW u).mpr hu_bd
     have hgt : (7 / 8 : ℝ)< Q8 u:=by linarith
     change GFun (u,x)=(faceData k).1.1 (v,x)
     simp only [GFun,hgt,dite_true]
     have hrad : QV u (by linarith)=⟨u,hu_bd⟩ :=
      sEx (Q2d u hu_bd)
     rw [hrad]
     change gBdFun (⟨u,⟨k,hu_face⟩⟩,x)=(faceData k).1.1 (v,x)
     rw [hgBd_eq k u hu_face x]
     refine cA (faceData k).1.1 (Prod.ext ?_ rfl)
     apply sEx;ext i
     change (_root_.stdSimplex.map (Fin.succAbove k) v).1 (Fin.succAbove k i)=v.1 i
     rw [Ql]
     rw [Finset.sum_eq_single i]
     ·simp
     ·intro j _ hj
      have : Fin.succAbove k j≠Fin.succAbove k i :=
       fun h=>hj (Fin.succAbove_right_injective h)
      simp [this]
     ·intro h;exact (h (fMU i)).elim
    ·apply ContinuousMap.ext
     intro ⟨⟨(v : _root_.stdSimplex ℝ (Fin (m+1))),s⟩,xt⟩
     let u : stdSimplex ℝ (Fin (m+2)) :=
      _root_.stdSimplex.map (Fin.succAbove k) v
     have hu_face : u∈XW m k:=by
      change (_root_.stdSimplex.map (Fin.succAbove k) v).1 k=0
      rw [Ql]
      simp [Fin.succAbove_ne]
     have hu_bd : u∈QJ m:=⟨k,hu_face⟩
     have hret_id : retMap (u,s)=⟨(u,s),Or.inl hu_bd⟩:=by
      apply sEx
      change Xt m (X4 m (u,s))=(u,s)
      rw [Q3f (u,s) hu_bd,Q1o (u,s) hu_bd]
     change KBoxFun (retMap (u,s),xt)=(faceData k).1.2 ((v,s),xt)
     rw [hret_id,hKBox_bd ⟨u,hu_bd⟩ s xt,hKBd_eq k u hu_face s xt]
     refine cA (faceData k).1.2 (Prod.ext (Prod.ext ?_ rfl) rfl)
     apply sEx;ext i
     change (_root_.stdSimplex.map (Fin.succAbove k) v).1 (Fin.succAbove k i)=v.1 i
     rw [Ql]
     rw [Finset.sum_eq_single i]
     ·simp
     ·intro j _ hj
      have : Fin.succAbove k j≠Fin.succAbove k i :=
       fun h=>hj (Fin.succAbove_right_injective h)
      simp [this]
     ·intro h;exact (h (fMU i)).elim
   ext d x
   obtain ⟨k,α,rfl⟩:=Q1u x
   exact cA (fun η=>η.app d (SSet.stdSimplex.objEquiv.symm α)) (hface_eq k)
  ·apply SSet.yonedaEquiv.injective
   rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
   apply ContinuousMap.ext
   intro ⟨u,xt⟩
   have hret_one : retMap (u,1)=⟨(u,1),Or.inr rfl⟩:=by
    apply sEx
    change Xt m (X4 m (u,1))=(u,1)
    rw [Q34 u,Q3o u]
    rfl
   change KBoxFun (retMap (u,1),xt)=h (u,xt)
   rw [hret_one,hKBox_one u xt (Or.inr rfl)]
end
theorem exponentialProperty_proof : OMA.S_mo_415439.exponentialProperty.{u}:=by
 intro T Y
 refine ⟨TopCat.of (ExpSpace T Y),Q52 T Y,fun X=>?_⟩
 rw [← Q2x T Y X]
 have h1 : OMA.S_mo_415439.realizesEquivalence (Q0t T Y X) :=
  Q0m T Y X
 have h2 : OMA.S_mo_415439.realizesEquivalence (Q0i T Y X) :=
  Q00 (Q0i T Y X) (Q0a T Y X)
 unfold OMA.S_mo_415439.realizesEquivalence at h1 h2 ⊢
 rw [Functor.map_comp]
 exact Q1m h1 h2
end
section
def XH (X : Type u) [tSp X] : Prop :=
 ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (U : Set E),
  IsOpen U∧∃ (i : C(X,U)) (r : C(U,X)),
   Nonempty (cH (r.comp i) (cId X))
theorem Q47 : OMA.S_mo_415439.HasCWType (ULift.{u} Unit):=by
 refine ⟨TopCat.of (ULift.{u} Unit),inferInstance,?_,⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
 have hdisc : _root_.IsDiscrete (sU : Set (ULift.{u} Unit)):=by
  rw [isDiscrete_iff_discreteTopology]
  infer_instance
 exact ⟨Topology.CWComplex.OfDiscreteClosed hdisc isClosed_univ⟩
lemma Zw {X Y : Type u} [tSp X] [tSp Y]
  (e : ContinuousMap.HomotopyEquiv X Y) (h : XH Y) : XH X:=by
 rcases h with ⟨E,hN,hS,U,hU,i,r,⟨H⟩⟩
 refine ⟨E,hN,hS,U,hU,i.comp e.toFun,e.invFun.comp r,?_⟩
 have h1 : cH ((e.invFun.comp r).comp (i.comp e.toFun))
   (e.invFun.comp e.toFun):={
  toFun p:=e.invFun (H (p.1,e.toFun p.2))
  continuous_toFun:=e.invFun.continuous.comp
   (H.continuous.comp (cF.prodMk (e.toFun.continuous.comp cS)))
  map_zero_left x:=by simp [H.apply_zero]
  map_one_left x:=by simp [H.apply_one]
 }
 exact ⟨h1.trans e.left_inv.some⟩
end
section
def Q0 (t : ℝ) : uI :=
 ⟨max 0 (min 1 t),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
lemma Q3 : Continuous Q0 :=
 cMk (cK.max (cK.min cI)) _
lemma Qd {t : ℝ} (h0 : 0≤ t) (h1 : t≤ 1) : (Q0 t : ℝ)=t:=by
 change max 0 (min 1 t)=t
 rw [min_eq_right h1,max_eq_right h0]
lemma Q4 {t : ℝ} (h : t≤ 0) : Q0 t=0:=by
 apply sEx
 change max 0 (min 1 t)=0
 rw [min_eq_right (h.trans zero_le_one),max_eq_left h]
lemma Q2 {t : ℝ} (h : 1≤ t) : Q0 t=1:=by
 apply sEx
 change max 0 (min 1 t)=1
 rw [min_eq_left h,max_eq_right zero_le_one]
def Qt {X : Type*} [tSp X]
  (p q : C(uI,X)) (hpq : p 1=q 0) : C(uI,X) where
 toFun t :=
  if (t : ℝ)≤ 1 / 2 then p (Q0 (2*(t : ℝ)))
  else q (Q0 (2*(t : ℝ) - 1))
 continuous_toFun:=by
  refine Continuous.if_le
   (p.continuous.comp (Q3.comp (cK.mul cV)))
   (q.continuous.comp (Q3.comp ((cK.mul cV).sub cK)))
   cV cK ?_
  intro t ht
  have h1 : Q0 (2*(t : ℝ))=1:=Q2 (by linarith)
  have h0 : Q0 (2*(t : ℝ) - 1)=0:=Q4 (by linarith)
  rw [h1,h0,hpq]
lemma Qm {X : Type*} [tSp X]
  (p q : C(uI,X)) (hpq : p 1=q 0) :
  Qt p q hpq 0=p 0:=by
 change (if (0 : ℝ)≤ 1 / 2 then p (Q0 (2*0)) else _)=p 0
 have hle : (0 : ℝ)≤ 1 / 2:=by norm_num
 rw [if_pos hle,mul_zero,Q4 le_rfl]
lemma Qn {X : Type*} [tSp X]
  (p q : C(uI,X)) (hpq : p 1=q 0) :
  Qt p q hpq 1=q 1:=by
 change (if (1 : ℝ)≤ 1 / 2 then _ else q (Q0 (2*1 - 1)))=q 1
 have hnot : ¬ ((1 : ℝ)≤ 1 / 2):=by norm_num
 rw [if_neg hnot]
 have h1 : Q0 (2*(1 : ℝ) - 1)=1:=Q2 (by norm_num)
 rw [h1]
lemma Qk {Z X : Type*} [tSp Z] [tSp X]
  (p q : Z→ C(uI,X)) (hpq : ∀ z,p z 1=q z 0)
  (hp : Continuous (fun a : Z×uI=>p a.1 a.2))
  (hq : Continuous (fun a : Z×uI=>q a.1 a.2)) :
  Continuous (fun a : Z×uI=>Qt (p a.1) (q a.1) (hpq a.1) a.2):=by
 refine Continuous.if_le
  (hp.comp (cF.prodMk (Q3.comp (cK.mul (cV.comp cS)))))
  (hq.comp (cF.prodMk (Q3.comp ((cK.mul (cV.comp cS)).sub cK))))
  (cV.comp cS) cK ?_
 intro ⟨z,t⟩ ht
 have h1 : Q0 (2*(t : ℝ))=1:=Q2 (by linarith)
 have h0 : Q0 (2*(t : ℝ) - 1)=0:=Q4 (by linarith)
 rw [h1,h0,hpq z]
lemma Q4y {X Y : Type*} [tSp X] [tSp Y]
  (f : C(X,Y)) (p q : C(uI,X)) (hpq : p 1=q 0) :
  f.comp (Qt p q hpq) =
   Qt (f.comp p) (f.comp q) (cA f hpq):=by
 apply ContinuousMap.ext;intro t
 change f (if (t : ℝ)≤ 1 / 2 then p (Q0 (2*(t : ℝ))) else q (Q0 (2*(t : ℝ) - 1))) =
  (if (t : ℝ)≤ 1 / 2 then f (p (Q0 (2*(t : ℝ)))) else f (q (Q0 (2*(t : ℝ) - 1))))
 split_ifs <;> rfl
lemma Q49 {X : Type*} [tSp X]
  (p : C(uI,X)) (t : uI) :
  Qt (ContinuousMap.const uI (p 0)) p rfl t =
   p (Q0 (2*(t : ℝ) - 1)):=by
 change (if (t : ℝ)≤ 1 / 2 then p 0 else p (Q0 (2*(t : ℝ) - 1)))=_
 split_ifs with h
 ·rw [Q4 (by linarith)]
 ·rfl
lemma Q44 {X : Type*} [tSp X]
  (p : C(uI,X)) (t : uI) :
  Qt p (ContinuousMap.const uI (p 1)) rfl t =
   p (Q0 (2*(t : ℝ))):=by
 change (if (t : ℝ)≤ 1 / 2 then p (Q0 (2*(t : ℝ))) else p 1)=_
 split_ifs with h
 ·rfl
 ·rw [Q2 (by linarith)]
end
section
lemma Z1 {X Y : Type*} [tSp X] [tSp Y]
  {U : Set Y} (hU : IsOpen U) {F : X×uI→ Y} (hF : Continuous F) :
  IsOpen { x : X | ∀ t : uI,F (x,t)∈U }:=by
 rw [isOpen_iff_mem_nhds]
 intro x hx
 have hsub : {x}×ˢ(sU : Set uI)⊆F ⁻¹' U:=by
  rintro ⟨x',t⟩ ⟨hx',_⟩
  have hx'' : x'=x:=Set.mem_singleton_iff.mp hx'
  subst hx''
  exact hx t
 obtain ⟨V,W,hV,_,hxV,hW,hVW⟩ :=
  generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hF) hsub
 refine Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) ?_
 intro x' hx' t
 exact hVW ⟨hx',hW (sUn t)⟩
theorem Q14 {A B C : TopCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
  (hA : XH A) (hB : XH B) (hC : XH C) :
  XH (HP f g):=by
 rcases hA with ⟨EA,hNA,hSA,UA,hUA,iA,rA,⟨HA⟩⟩
 rcases hB with ⟨EB,hNB,hSB,UB,hUB,iB,rB,⟨HB⟩⟩
 rcases hC with ⟨EC,hNC,hSC,UC,hUC,iC,rC,⟨HC⟩⟩
 let E:=EA×EB×C(uI,EC)
 let W0 : Set E:={ q | q.1∈UA∧q.2.1∈UB∧∀ t : uI,q.2.2 t∈UC }
 have hW0_open : IsOpen W0:=by
  have h1 : IsOpen { q : E | q.1∈UA }:=hUA.preimage cF
  have h2 : IsOpen { q : E | q.2.1∈UB }:=hUB.preimage (cF.comp cS)
  have h3 : IsOpen { q : E | ∀ t : uI,q.2.2 t∈UC } :=
   Z1 hUC (continuous_eval.comp ((cS.comp cS).prodMap cI))
  exact h1.inter (h2.inter h3)
 let F1 : W0×uI→ EC:=fun p =>
  (1 - (p.2 : ℝ))•(iC (f (rA ⟨p.1.1.1,p.1.2.1⟩))).1+(p.2 : ℝ)•(p.1.1.2.2 0)
 have hF1_cont : Continuous F1:=by
  have hleft : Continuous (fun p : W0×uI=>(iC (f (rA ⟨p.1.1.1,p.1.2.1⟩))).1) :=
   cV.comp (iC.continuous.comp (f.hom.continuous.comp
    (rA.continuous.comp ((cF.comp (cV.comp cF)).subtype_mk
     (fun p : W0×uI=>p.1.2.1)))))
  have hright : Continuous (fun p : W0×uI=>p.1.1.2.2 0) :=
   continuous_eval.comp
    ((cS.comp (cS.comp (cV.comp cF))).prodMk
     cK)
  exact ((cK.sub (cV.comp cS)).smul hleft).add
   ((cV.comp cS).smul hright)
 let F2 : W0×uI→ EC:=fun p =>
  (1 - (p.2 : ℝ))•(p.1.1.2.2 1)+(p.2 : ℝ)•(iC (g (rB ⟨p.1.1.2.1,p.1.2.2.1⟩))).1
 have hF2_cont : Continuous F2:=by
  have hleft : Continuous (fun p : W0×uI=>p.1.1.2.2 1) :=
   continuous_eval.comp
    ((cS.comp (cS.comp (cV.comp cF))).prodMk
     cK)
  have hright : Continuous (fun p : W0×uI=>(iC (g (rB ⟨p.1.1.2.1,p.1.2.2.1⟩))).1) :=
   cV.comp (iC.continuous.comp (g.hom.continuous.comp
    (rB.continuous.comp ((cF.comp (cS.comp (cV.comp cF))).subtype_mk
     (fun p : W0×uI=>p.1.2.2.1)))))
  exact ((cK.sub (cV.comp cS)).smul hleft).add
   ((cV.comp cS).smul hright)
 let W_sub : Set W0 :=
  {q | (∀ t : uI,F1 (q,t)∈UC)∧(∀ t : uI,F2 (q,t)∈UC) }
 have hW_sub_open : IsOpen W_sub :=
  (Z1 hUC hF1_cont).inter (Z1 hUC hF2_cont)
 let W : Set E:=Subtype.val '' W_sub
 have hW_open : IsOpen W:=hW0_open.isOpenMap_subtype_val _ hW_sub_open
 let pathA (a : A) : C(uI,EC) :=
  ⟨fun s=>(iC (f (HA (s,a)))).1,
   cV.comp (iC.continuous.comp (f.hom.continuous.comp
    (HA.continuous.comp (cI.prodMk cK))))⟩
 let pathB (b : B) : C(uI,EC) :=
  ⟨fun s=>(iC (g (HB (unitInterval.symm s,b)))).1,
   cV.comp (iC.continuous.comp (g.hom.continuous.comp
    (HB.continuous.comp (unitInterval.continuous_symm.prodMk cK))))⟩
 let pathMid (z : HP f g) : C(uI,EC) :=
  ⟨fun s=>(iC (z.1.2 s)).1,
   cV.comp (iC.continuous.comp z.1.2.continuous)⟩
 have hMidB (z : HP f g) :
   pathMid z 1=pathB z.1.1.2 0:=by
  change (iC (z.1.2 1)).1=(iC (g (HB (unitInterval.symm 0,z.1.1.2)))).1
  rw [z.2.2,unitInterval.symm_zero,HB.apply_one];rfl
 let pathBC (z : HP f g) : C(uI,EC) :=
  Qt (pathMid z) (pathB z.1.1.2) (hMidB z)
 have hABC (z : HP f g) :
   pathA z.1.1.1 1=pathBC z 0:=by
  rw [Qm]
  change (iC (f (HA (1,z.1.1.1)))).1=(iC (z.1.2 0)).1
  rw [HA.apply_one,z.2.1];rfl
 let pathI (z : HP f g) : C(uI,EC) :=
  Qt (pathA z.1.1.1) (pathBC z) (hABC z)
 have hpathI_mem (z : HP f g) (t : uI) :
   pathI z t∈UC:=by
  change (if (t : ℝ)≤ 1 / 2 then pathA z.1.1.1 _ else pathBC z _)∈UC
  split_ifs with h1
  ·exact (iC _).2
  ·change (if _ then pathMid z _ else pathB z.1.1.2 _)∈UC
   split_ifs <;> exact (iC _).2
 have hpathI_zero (z : HP f g) :
   pathI z 0=(iC (f (rA (iA z.1.1.1)))).1:=by
  rw [Qm]
  change (iC (f (HA (0,z.1.1.1)))).1=_
  rw [HA.apply_zero];rfl
 have hpathI_one (z : HP f g) :
   pathI z 1=(iC (g (rB (iB z.1.1.2)))).1:=by
  rw [Qn,Qn]
  change (iC (g (HB (unitInterval.symm 1,z.1.1.2)))).1=_
  rw [unitInterval.symm_one,HB.apply_zero];rfl
 have hI_mem (z : HP f g) :
   ((iA z.1.1.1).1,(iB z.1.1.2).1,pathI z)∈W:=by
  refine ⟨⟨((iA z.1.1.1).1,(iB z.1.1.2).1,pathI z),
    ⟨(iA z.1.1.1).2,(iB z.1.1.2).2,hpathI_mem z⟩⟩,⟨?_,?_⟩,rfl⟩
  ·intro t
   change (1 - (t : ℝ))•(iC (f (rA (iA z.1.1.1)))).1+(t : ℝ)•pathI z 0∈UC
   rw [hpathI_zero z,← add_smul]
   have h1 : (1 - (t : ℝ))+(t : ℝ)=1:=by ring
   rw [h1,one_smul]
   exact (iC _).2
  ·intro t
   change (1 - (t : ℝ))•pathI z 1+(t : ℝ)•(iC (g (rB (iB z.1.1.2)))).1∈UC
   rw [hpathI_one z,← add_smul]
   have h1 : (1 - (t : ℝ))+(t : ℝ)=1:=by ring
   rw [h1,one_smul]
   exact (iC _).2
 have hpathI_cont : Continuous pathI:=by
  have hA_unc : Continuous (fun p : HP f g×uI=>pathA p.1.1.1.1 p.2) :=
   cV.comp (iC.continuous.comp (f.hom.continuous.comp
    (HA.continuous.comp (cS.prodMk
     (cF.comp (cF.comp (cV.comp cF)))))))
  have hMid_unc : Continuous (fun p : HP f g×uI=>pathMid p.1 p.2) :=
   cV.comp (iC.continuous.comp
    (continuous_eval.comp ((cS.comp (cV.comp cF)).prodMk cS)))
  have hB_unc : Continuous (fun p : HP f g×uI=>pathB p.1.1.1.2 p.2) :=
   cV.comp (iC.continuous.comp (g.hom.continuous.comp
    (HB.continuous.comp ((unitInterval.continuous_symm.comp cS).prodMk
     (cS.comp (cF.comp (cV.comp cF)))))))
  have hBC_unc:=Qk pathMid (fun z=>pathB z.1.1.2) hMidB hMid_unc hB_unc
  have hI_unc:=Qk (fun z=>pathA z.1.1.1) pathBC hABC hA_unc hBC_unc
  exact (ContinuousMap.curry ⟨_,hI_unc⟩).continuous
 let iP : C(HP f g,W) :=
  ⟨fun z=>⟨((iA z.1.1.1).1,(iB z.1.1.2).1,pathI z),hI_mem z⟩,
   cMk
    ((cV.comp (iA.continuous.comp (cF.comp (cF.comp cV)))).prodMk
     ((cV.comp (iB.continuous.comp (cS.comp (cF.comp cV)))).prodMk
      hpathI_cont))
    _⟩
 have hW_mem0 (q : W) : q.1∈W0:=by
  obtain ⟨w,_,hwval⟩:=q.2
  exact hwval ▸ w.2
 have hW_seg1 (q : W) (t : uI) :
   (1 - (t : ℝ))•(iC (f (rA ⟨q.1.1,(hW_mem0 q).1⟩))).1+(t : ℝ)•q.1.2.2 0∈UC:=by
  obtain ⟨w,hw,hwval⟩:=q.2
  have h1 : (⟨q.1,hW_mem0 q⟩ : W0)=w:=sEx hwval.symm
  have ht:=hw.1 t
  rwa [← h1] at ht
 have hW_seg2 (q : W) (t : uI) :
   (1 - (t : ℝ))•q.1.2.2 1+(t : ℝ)•(iC (g (rB ⟨q.1.2.1,(hW_mem0 q).2.1⟩))).1∈UC:=by
  obtain ⟨w,hw,hwval⟩:=q.2
  have h1 : (⟨q.1,hW_mem0 q⟩ : W0)=w:=sEx hwval.symm
  have ht:=hw.2 t
  rwa [← h1] at ht
 let aOf (q : W) : A:=rA ⟨q.1.1,(hW_mem0 q).1⟩
 let bOf (q : W) : B:=rB ⟨q.1.2.1,(hW_mem0 q).2.1⟩
 have haOf_cont : Continuous aOf :=
  rA.continuous.comp ((cF.comp cV).subtype_mk (fun q : W=>(hW_mem0 q).1))
 have hbOf_cont : Continuous bOf :=
  rB.continuous.comp ((cF.comp (cS.comp cV)).subtype_mk
   (fun q : W=>(hW_mem0 q).2.1))
 let segL (q : W) : C(uI,UC) :=
  ⟨fun t=>⟨(1 - (t : ℝ))•(iC (f (aOf q))).1+(t : ℝ)•q.1.2.2 0,hW_seg1 q t⟩,
   cMk
    (((cK.sub cV).smul cK).add
     (cV.smul cK))
    _⟩
 let segM (q : W) : C(uI,UC) :=
  ⟨fun t=>⟨q.1.2.2 t,(hW_mem0 q).2.2 t⟩,
   cMk q.1.2.2.continuous _⟩
 let segR (q : W) : C(uI,UC) :=
  ⟨fun t=>⟨(1 - (t : ℝ))•q.1.2.2 1+(t : ℝ)•(iC (g (bOf q))).1,hW_seg2 q t⟩,
   cMk
    (((cK.sub cV).smul cK).add
     (cV.smul cK))
    _⟩
 have hsegMR (q : W) : segM q 1=segR q 0:=by
  apply sEx;change q.1.2.2 1=(1 - (0 : ℝ))•q.1.2.2 1+(0 : ℝ)•_;simp
 let segMR (q : W) : C(uI,UC):=Qt (segM q) (segR q) (hsegMR q)
 have hsegLMR (q : W) : segL q 1=segMR q 0:=by
  rw [Qm];apply sEx
  change (1 - (1 : ℝ))•_+(1 : ℝ)•q.1.2.2 0=q.1.2.2 0;simp
 let segAll (q : W) : C(uI,UC):=Qt (segL q) (segMR q) (hsegLMR q)
 let capL (q : W) : C(uI,C) :=
  ⟨fun t=>HC (unitInterval.symm t,f (aOf q)),
   HC.continuous.comp (unitInterval.continuous_symm.prodMk cK)⟩
 let capR (q : W) : C(uI,C) :=
  ⟨fun t=>HC (t,g (bOf q)),
   HC.continuous.comp (cI.prodMk cK)⟩
 have hMidCapR (q : W) : (rC.comp (segAll q)) 1=capR q 0:=by
  change rC (segAll q 1)=HC (0,g (bOf q))
  rw [HC.apply_zero,Qn,Qn]
  change rC (segR q 1)=rC (iC (g (bOf q)))
  congr 1;apply sEx
  change (1 - (1 : ℝ))•_+(1 : ℝ)•(iC (g (bOf q))).1=(iC (g (bOf q))).1;simp
 let midCapR (q : W) : C(uI,C):=Qt (rC.comp (segAll q)) (capR q) (hMidCapR q)
 have hCapLAll (q : W) : capL q 1=midCapR q 0:=by
  rw [Qm]
  change HC (unitInterval.symm 1,f (aOf q))=rC (segAll q 0)
  rw [unitInterval.symm_one,HC.apply_zero,Qm]
  change rC (iC (f (aOf q)))=rC (segL q 0)
  congr 1;apply sEx
  change (iC (f (aOf q))).1=(1 - (0 : ℝ))•(iC (f (aOf q))).1+(0 : ℝ)•_;simp
 let pathR (q : W) : C(uI,C):=Qt (capL q) (midCapR q) (hCapLAll q)
 have hpathR_cont : Continuous pathR:=by
  have hsegL_u : Continuous (fun p : W×uI=>segL p.1 p.2) :=
   cMk
    (((cK.sub (cV.comp cS)).smul
      (cV.comp (iC.continuous.comp (f.hom.continuous.comp (haOf_cont.comp cF))))).add
     ((cV.comp cS).smul
      (continuous_eval.comp ((cS.comp (cS.comp (cV.comp cF))).prodMk cK))))
    _
  have hsegM_u : Continuous (fun p : W×uI=>segM p.1 p.2) :=
   cMk
    (continuous_eval.comp ((cS.comp (cS.comp (cV.comp cF))).prodMk cS))
    _
  have hsegR_u : Continuous (fun p : W×uI=>segR p.1 p.2) :=
   cMk
    (((cK.sub (cV.comp cS)).smul
      (continuous_eval.comp ((cS.comp (cS.comp (cV.comp cF))).prodMk cK))).add
     ((cV.comp cS).smul
      (cV.comp (iC.continuous.comp (g.hom.continuous.comp (hbOf_cont.comp cF))))))
    _
  have hsegMR_u:=Qk segM segR hsegMR hsegM_u hsegR_u
  have hsegAll_u:=Qk segL segMR hsegLMR hsegL_u hsegMR_u
  have hcapL_u : Continuous (fun p : W×uI=>capL p.1 p.2) :=
   HC.continuous.comp ((unitInterval.continuous_symm.comp cS).prodMk
    (f.hom.continuous.comp (haOf_cont.comp cF)))
  have hcapR_u : Continuous (fun p : W×uI=>capR p.1 p.2) :=
   HC.continuous.comp (cS.prodMk
    (g.hom.continuous.comp (hbOf_cont.comp cF)))
  have hmidCapR_u:=Qk (fun q=>rC.comp (segAll q)) capR hMidCapR
   (rC.continuous.comp hsegAll_u) hcapR_u
  have hpathR_u:=Qk capL midCapR hCapLAll hcapL_u hmidCapR_u
  exact (ContinuousMap.curry ⟨_,hpathR_u⟩).continuous
 let rP : C(W,HP f g) :=
  ⟨fun q=>⟨((aOf q,bOf q),pathR q),⟨by
    rw [Qm]
    change HC (unitInterval.symm 0,f (aOf q))=f (aOf q)
    rw [unitInterval.symm_zero,HC.apply_one];rfl,by
    rw [Qn,Qn]
    change HC (1,g (bOf q))=g (bOf q)
    rw [HC.apply_one];rfl⟩⟩,
   cMk ((haOf_cont.prodMk hbOf_cont).prodMk hpathR_cont) _⟩
 refine ⟨E,inferInstance,inferInstance,W,hW_open,iP,rP,?_⟩
 let basePath (z : HP f g) : C(uI,C) :=
  let p1 : C(uI,C):=⟨fun s=>f (HA (s,z.1.1.1)),
   f.hom.continuous.comp (HA.continuous.comp (cI.prodMk cK))⟩
  let p3 : C(uI,C):=⟨fun s=>g (HB (unitInterval.symm s,z.1.1.2)),
   g.hom.continuous.comp (HB.continuous.comp (unitInterval.continuous_symm.prodMk cK))⟩
  have h23 : z.1.2 1=p3 0:=by
   change z.1.2 1=g (HB (unitInterval.symm 0,z.1.1.2))
   rw [z.2.2,unitInterval.symm_zero,HB.apply_one];rfl
  let p23:=Qt z.1.2 p3 h23
  have h123 : p1 1=p23 0:=by
   rw [Qm];change f (HA (1,z.1.1.1))=z.1.2 0;rw [HA.apply_one,z.2.1];rfl
  Qt p1 p23 h123
 have hbase_cont : Continuous (fun p : HP f g×uI=>basePath p.1 p.2):=by
  have h1 : Continuous (fun p : HP f g×uI=>f (HA (p.2,p.1.1.1.1))) :=
   f.hom.continuous.comp (HA.continuous.comp (cS.prodMk
    (cF.comp (cF.comp (cV.comp cF)))))
  have h2 : Continuous (fun p : HP f g×uI=>p.1.1.2 p.2) :=
   continuous_eval.comp ((cS.comp (cV.comp cF)).prodMk cS)
  have h3 : Continuous (fun p : HP f g×uI=>g (HB (unitInterval.symm p.2,p.1.1.1.2))) :=
   g.hom.continuous.comp (HB.continuous.comp ((unitInterval.continuous_symm.comp cS).prodMk
    (cS.comp (cF.comp (cV.comp cF)))))
  let p23fun : HP f g→ C(uI,C):=fun z =>
   Qt z.1.2
    ⟨fun s=>g (HB (unitInterval.symm s,z.1.1.2)),
     g.hom.continuous.comp (HB.continuous.comp (unitInterval.continuous_symm.prodMk cK))⟩
    (by change z.1.2 1=g (HB (unitInterval.symm 0,z.1.1.2));rw [z.2.2,unitInterval.symm_zero,HB.apply_one];rfl)
  have h23 : Continuous (fun p : HP f g×uI=>p23fun p.1 p.2) :=
   Qk
    (fun z : HP f g=>z.1.2)
    (fun z : HP f g =>
     ⟨fun s=>g (HB (unitInterval.symm s,z.1.1.2)),
      g.hom.continuous.comp (HB.continuous.comp (unitInterval.continuous_symm.prodMk cK))⟩)
    (fun z=>by change z.1.2 1=g (HB (unitInterval.symm 0,z.1.1.2));rw [z.2.2,unitInterval.symm_zero,HB.apply_one];rfl)
    h2 h3
  exact Qk
   (fun z : HP f g=>⟨fun s=>f (HA (s,z.1.1.1)),
    f.hom.continuous.comp (HA.continuous.comp (cI.prodMk cK))⟩)
   p23fun
   (fun z=>by
    dsimp only [p23fun];rw [Qm]
    change f (HA (1,z.1.1.1))=z.1.2 0;rw [HA.apply_one,z.2.1];rfl)
   h1 h23
 have hbase_zero (z : HP f g) : basePath z 0=f (rA (iA z.1.1.1)):=by
  rw [Qm];change f (HA (0,z.1.1.1))=_;rw [HA.apply_zero];rfl
 have hbase_one (z : HP f g) : basePath z 1=g (rB (iB z.1.1.2)):=by
  rw [Qn,Qn]
  change g (HB (unitInterval.symm 1,z.1.1.2))=_;rw [unitInterval.symm_one,HB.apply_zero];rfl
 let padBase (z : HP f g) : C(uI,C) :=
  let c0:=ContinuousMap.const uI (f (rA (iA z.1.1.1)))
  let c1:=ContinuousMap.const uI (g (rB (iB z.1.1.2)))
  Qt c0
   (Qt (basePath z) c1 (by change basePath z 1=g (rB (iB z.1.1.2));exact hbase_one z))
   (by rw [Qm];exact (hbase_zero z).symm)
 have hpadBase_cont : Continuous (fun p : HP f g×uI=>padBase p.1 p.2):=by
  have hc0 : Continuous (fun p : HP f g×uI=>f (rA (iA p.1.1.1.1))) :=
   f.hom.continuous.comp (rA.continuous.comp (iA.continuous.comp
    (cF.comp (cF.comp (cV.comp cF)))))
  have hc1 : Continuous (fun p : HP f g×uI=>g (rB (iB p.1.1.1.2))) :=
   g.hom.continuous.comp (rB.continuous.comp (iB.continuous.comp
    (cS.comp (cF.comp (cV.comp cF)))))
  let q23fun : HP f g→ C(uI,C):=fun z =>
   Qt (basePath z) (ContinuousMap.const uI (g (rB (iB z.1.1.2))))
    (by change basePath z 1=g (rB (iB z.1.1.2));exact hbase_one z)
  have h23 : Continuous (fun p : HP f g×uI=>q23fun p.1 p.2) :=
   Qk basePath
    (fun z : HP f g=>ContinuousMap.const uI (g (rB (iB z.1.1.2))))
    (fun z=>by change basePath z 1=g (rB (iB z.1.1.2));exact hbase_one z)
    hbase_cont hc1
  exact Qk
   (fun z : HP f g=>ContinuousMap.const uI (f (rA (iA z.1.1.1))))
   q23fun
   (fun z=>by dsimp only [q23fun];rw [Qm];exact (hbase_zero z).symm)
   hc0 h23
 have hsegAll_eq (z : HP f g) (t : uI) :
   segAll (iP z) t=iC (padBase z t):=by
  have hpi_eq : ∀ s : uI,(segM (iP z) s)=iC (basePath z s):=by
   intro s;apply sEx
   change pathI z s=(iC (basePath z s)).1
   unfold pathI pathBC basePath
   change (if (s : ℝ)≤ 1 / 2 then _ else if _ then _ else _) =
    (iC (if (s : ℝ)≤ 1 / 2 then _ else if _ then _ else _)).1
   split_ifs <;> rfl
  have hL_eq : ∀ s : uI,segL (iP z) s=iC (f (rA (iA z.1.1.1))):=by
   intro s;apply sEx
   change (1 - (s : ℝ))•(iC (f (rA (iA z.1.1.1)))).1+(s : ℝ)•pathI z 0=(iC (f (rA (iA z.1.1.1)))).1
   rw [hpathI_zero z,← add_smul]
   have : (1 - (s : ℝ))+(s : ℝ)=1:=by ring
   rw [this,one_smul]
  have hR_eq : ∀ s : uI,segR (iP z) s=iC (g (rB (iB z.1.1.2))):=by
   intro s;apply sEx
   change (1 - (s : ℝ))•pathI z 1+(s : ℝ)•(iC (g (rB (iB z.1.1.2)))).1=(iC (g (rB (iB z.1.1.2)))).1
   rw [hpathI_one z,← add_smul]
   have : (1 - (s : ℝ))+(s : ℝ)=1:=by ring
   rw [this,one_smul]
  change (if (t : ℝ)≤ 1 / 2 then segL (iP z) _ else if _ then segM (iP z) _ else segR (iP z) _) =
   iC (if (t : ℝ)≤ 1 / 2 then f (rA (iA z.1.1.1)) else if _ then basePath z _ else g (rB (iB z.1.1.2)))
  split_ifs
  ·exact hL_eq _
  ·exact hpi_eq _
  ·exact hR_eq _
 let stage1Path (v : uI) (z : HP f g) : C(uI,C) :=
  let cL : C(uI,C):=⟨fun t=>HC (Q0 (1 - (1 - (v : ℝ))*(t : ℝ)),f (rA (iA z.1.1.1))),
   HC.continuous.comp ((Q3.comp (cK.sub (cK.mul cV))).prodMk cK)⟩
  let cM : C(uI,C):=⟨fun t=>HC (v,padBase z t),
   HC.continuous.comp (cK.prodMk (padBase z).continuous)⟩
  let cR : C(uI,C):=⟨fun t=>HC (Q0 ((v : ℝ)+(1 - (v : ℝ))*(t : ℝ)),g (rB (iB z.1.1.2))),
   HC.continuous.comp ((Q3.comp (cK.add (cK.mul cV))).prodMk cK)⟩
  have hMR : cM 1=cR 0:=by
   change HC (v,padBase z 1)=HC (Q0 ((v : ℝ)+(1 - (v : ℝ))*0),g (rB (iB z.1.1.2)))
   have h1 : padBase z 1=g (rB (iB z.1.1.2)):=by rw [Qn,Qn];rfl
   have h2 : Q0 ((v : ℝ)+(1 - (v : ℝ))*0)=v:=by
    apply sEx;rw [mul_zero,add_zero,Qd v.2.1 v.2.2]
   rw [h1,h2]
  let cMR:=Qt cM cR hMR
  have hLMR : cL 1=cMR 0:=by
   rw [Qm]
   change HC (Q0 (1 - (1 - (v : ℝ))*1),f (rA (iA z.1.1.1)))=HC (v,padBase z 0)
   have h1 : padBase z 0=f (rA (iA z.1.1.1)):=by rw [Qm];rfl
   have h2 : Q0 (1 - (1 - (v : ℝ))*1)=v:=by
    apply sEx;rw [mul_one,sub_sub_cancel,Qd v.2.1 v.2.2]
   rw [h1,h2]
  Qt cL cMR hLMR
 have hstage1_cont : Continuous (fun p : (uI×HP f g)×uI =>
   stage1Path p.1.1 p.1.2 p.2):=by
  have hcL : Continuous (fun p : (uI×HP f g)×uI =>
    HC (Q0 (1 - (1 - (p.1.1 : ℝ))*(p.2 : ℝ)),f (rA (iA p.1.2.1.1.1)))) :=
   HC.continuous.comp ((Q3.comp
    (cK.sub ((cK.sub (cV.comp (cF.comp cF))).mul
     (cV.comp cS)))).prodMk
    (f.hom.continuous.comp (rA.continuous.comp (iA.continuous.comp
     (cF.comp (cF.comp (cV.comp (cS.comp cF))))))))
  have hcM : Continuous (fun p : (uI×HP f g)×uI =>
    HC (p.1.1,padBase p.1.2 p.2)) :=
   HC.continuous.comp ((cF.comp cF).prodMk
    (hpadBase_cont.comp ((cS.comp cF).prodMk cS)))
  have hcR : Continuous (fun p : (uI×HP f g)×uI =>
    HC (Q0 ((p.1.1 : ℝ)+(1 - (p.1.1 : ℝ))*(p.2 : ℝ)),g (rB (iB p.1.2.1.1.2)))) :=
   HC.continuous.comp ((Q3.comp
    ((cV.comp (cF.comp cF)).add
     ((cK.sub (cV.comp (cF.comp cF))).mul
      (cV.comp cS)))).prodMk
    (g.hom.continuous.comp (rB.continuous.comp (iB.continuous.comp
     (cS.comp (cF.comp (cV.comp (cS.comp cF))))))))
  let cMRfun (p : uI×HP f g) : C(uI,C) :=
   Qt
    ⟨fun t=>HC (p.1,padBase p.2 t),HC.continuous.comp (cK.prodMk (padBase p.2).continuous)⟩
    ⟨fun t=>HC (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(t : ℝ)),g (rB (iB p.2.1.1.2))),
     HC.continuous.comp ((Q3.comp (cK.add (cK.mul cV))).prodMk cK)⟩
    (by
     change HC (p.1,padBase p.2 1)=HC (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*0),g (rB (iB p.2.1.1.2)))
     have h1 : padBase p.2 1=g (rB (iB p.2.1.1.2)):=by rw [Qn,Qn];rfl
     have h2 : Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*0)=p.1:=by
      apply sEx;rw [mul_zero,add_zero,Qd p.1.2.1 p.1.2.2]
     rw [h1,h2])
  have hMR : Continuous (fun q : (uI×HP f g)×uI =>
    cMRfun q.1 q.2) :=
   Qk
    (fun p : uI×HP f g =>
     ⟨fun t=>HC (p.1,padBase p.2 t),HC.continuous.comp (cK.prodMk (padBase p.2).continuous)⟩)
    (fun p : uI×HP f g =>
     ⟨fun t=>HC (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(t : ℝ)),g (rB (iB p.2.1.1.2))),
      HC.continuous.comp ((Q3.comp (cK.add (cK.mul cV))).prodMk cK)⟩)
    (fun p=>by
     change HC (p.1,padBase p.2 1)=HC (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*0),g (rB (iB p.2.1.1.2)))
     have h1 : padBase p.2 1=g (rB (iB p.2.1.1.2)):=by rw [Qn,Qn];rfl
     have h2 : Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*0)=p.1:=by
      apply sEx;rw [mul_zero,add_zero,Qd p.1.2.1 p.1.2.2]
     rw [h1,h2])
    hcM hcR
  exact Qk
   (fun p : uI×HP f g =>
    ⟨fun t=>HC (Q0 (1 - (1 - (p.1 : ℝ))*(t : ℝ)),f (rA (iA p.2.1.1.1))),
     HC.continuous.comp ((Q3.comp (cK.sub (cK.mul cV))).prodMk cK)⟩)
   cMRfun
   (fun p=>by
    dsimp only [cMRfun];rw [Qm]
    change HC (Q0 (1 - (1 - (p.1 : ℝ))*1),f (rA (iA p.2.1.1.1)))=HC (p.1,padBase p.2 0)
    have h1 : padBase p.2 0=f (rA (iA p.2.1.1.1)):=by rw [Qm];rfl
    have h2 : Q0 (1 - (1 - (p.1 : ℝ))*1)=p.1:=by
     apply sEx;rw [mul_one,sub_sub_cancel,Qd p.1.2.1 p.1.2.2]
    rw [h1,h2])
   hcL hMR
 let stage1End : C(HP f g,HP f g) :=
  ⟨fun z=>⟨((rA (iA z.1.1.1),rB (iB z.1.1.2)),stage1Path 1 z),⟨by
    rw [Qm]
    change HC (Q0 (1 - (1 - (1 : ℝ))*0),f (rA (iA z.1.1.1)))=_
    rw [Q2 (by norm_num),HC.apply_one];rfl,by
    rw [Qn,Qn]
    change HC (Q0 ((1 : ℝ)+(1 - 1)*1),g (rB (iB z.1.1.2)))=_
    rw [Q2 (by norm_num),HC.apply_one];rfl⟩⟩,
   cMk
    (((rA.continuous.comp (iA.continuous.comp (cF.comp (cF.comp cV)))).prodMk
     (rB.continuous.comp (iB.continuous.comp (cS.comp (cF.comp cV))))).prodMk
     ((ContinuousMap.curry ⟨_,hstage1_cont⟩).continuous.comp (cK.prodMk cI))) _⟩
 let H1 : cH (rP.comp iP) stage1End:={
  toFun p:=⟨((rA (iA p.2.1.1.1),rB (iB p.2.1.1.2)),stage1Path p.1 p.2),⟨by
    rw [Qm]
    change HC (Q0 (1 - (1 - (p.1 : ℝ))*0),f (rA (iA p.2.1.1.1)))=_
    rw [mul_zero,sub_zero,Q2 le_rfl,HC.apply_one];rfl,by
    rw [Qn,Qn]
    change HC (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*1),g (rB (iB p.2.1.1.2)))=_
    have : (p.1 : ℝ)+(1 - (p.1 : ℝ))*1=1:=by ring
    rw [this,Q2 le_rfl,HC.apply_one];rfl⟩⟩
  continuous_toFun:=cMk
   (((rA.continuous.comp (iA.continuous.comp (cF.comp (cF.comp (cV.comp cS))))).prodMk
    (rB.continuous.comp (iB.continuous.comp (cS.comp (cF.comp (cV.comp cS)))))).prodMk
    (ContinuousMap.curry ⟨_,hstage1_cont⟩).continuous) _
  map_zero_left z:=by
   apply sEx;refine Prod.ext rfl ?_
   apply ContinuousMap.ext;intro t
   change (if (t : ℝ)≤ 1 / 2 then HC (Q0 (1 - (1 - (0 : ℝ))*_),_)
       else if _ then HC (0,padBase z _)
       else HC (Q0 ((0 : ℝ)+(1 - (0 : ℝ))*_),_)) =
    (if (t : ℝ)≤ 1 / 2 then HC (unitInterval.symm _,_)
    else if _ then rC (segAll (iP z) _)
    else HC (_,_))
   split_ifs
   ·refine cA (fun s=>HC (s,f (rA (iA z.1.1.1)))) (sEx ?_)
    change (Q0 (1 - (1 - 0)*(Q0 (2*(t : ℝ)) : ℝ)) : ℝ) =
     1 - (Q0 (2*(t : ℝ)) : ℝ)
    rw [sub_zero,one_mul,Qd (by linarith [(Q0 (2*(t : ℝ))).2.2])
     (by linarith [(Q0 (2*(t : ℝ))).2.1])]
   ·rw [HC.apply_zero,hsegAll_eq z];rfl
   ·refine cA (fun s=>HC (s,g (rB (iB z.1.1.2)))) (sEx ?_)
    rw [sub_zero,zero_add,one_mul,Qd (Q0 _).2.1 (Q0 _).2.2]
  map_one_left _:=rfl
 }
 let reparam0 : C(uI,uI) :=
  let c0 : C(uI,uI):=⟨fun _=>0,cK⟩
  let c1 : C(uI,uI):=⟨fun _=>1,cK⟩
  let cid : C(uI,uI):=⟨fun t=>t,cI⟩
  let pMid:=Qt c0
   (Qt cid c1 rfl)
   (by rw [Qm];rfl)
  Qt c0 (Qt pMid c1 (by rw [Qn,Qn];rfl))
   (by rw [Qm,Qm];rfl)
 have hreparam0_eq (z : HP f g) (t : uI) :
   stage1Path 1 z t=basePath z (reparam0 t):=by
  have hL (s : uI) :
    HC (Q0 (1 - (1 - (1 : ℝ))*(s : ℝ)),f (rA (iA z.1.1.1)))=basePath z 0:=by
   rw [sub_self,zero_mul,sub_zero,Q2 le_rfl,HC.apply_one];exact (hbase_zero z).symm
  have hR (s : uI) :
    HC (Q0 ((1 : ℝ)+(1 - 1)*(s : ℝ)),g (rB (iB z.1.1.2)))=basePath z 1:=by
   rw [sub_self,zero_mul,add_zero,Q2 le_rfl,HC.apply_one];exact (hbase_one z).symm
  change (if (t : ℝ)≤ 1 / 2 then _ else if _ then HC (1,padBase z _) else _) =
   basePath z (if (t : ℝ)≤ 1 / 2 then 0 else if _ then _ else 1)
  split_ifs
  ·exact hL _
  ·rw [HC.apply_one]
   change (if _ then f (rA (iA z.1.1.1)) else if _ then basePath z _ else g (rB (iB z.1.1.2))) =
    basePath z (if _ then 0 else if _ then _ else 1)
   split_ifs
   ·exact (hbase_zero z).symm
   ·rfl
   ·exact (hbase_one z).symm
  ·exact hR _
 let stage2End : C(HP f g,HP f g) :=
  ⟨fun z=>⟨((rA (iA z.1.1.1),rB (iB z.1.1.2)),basePath z),⟨hbase_zero z,hbase_one z⟩⟩,
   cMk
    (((rA.continuous.comp (iA.continuous.comp (cF.comp (cF.comp cV)))).prodMk
     (rB.continuous.comp (iB.continuous.comp (cS.comp (cF.comp cV))))).prodMk
     (ContinuousMap.curry ⟨_,hbase_cont⟩).continuous) _⟩
 let H2 : cH stage1End stage2End:={
  toFun p :=
   let qpath : C(uI,C):=⟨fun t =>
     basePath p.2 (Q0 ((1 - (p.1 : ℝ))*(reparam0 t : ℝ)+(p.1 : ℝ)*(t : ℝ))),
    (basePath p.2).continuous.comp (Q3.comp
     ((cK.mul (cV.comp reparam0.continuous)).add
      (cK.mul cV)))⟩
   ⟨((rA (iA p.2.1.1.1),rB (iB p.2.1.1.2)),qpath),⟨by
     have hr0 : reparam0 0=0:=by rw [Qm];rfl
     change basePath p.2 (Q0 ((1 - (p.1 : ℝ))*(reparam0 0 : ℝ)+(p.1 : ℝ)*0))=_
     rw [hr0];simp [Q4 le_rfl,hbase_zero],by
     have hr1 : reparam0 1=1:=by rw [Qn,Qn];rfl
     change basePath p.2 (Q0 ((1 - (p.1 : ℝ))*(reparam0 1 : ℝ)+(p.1 : ℝ)*1))=_
     rw [hr1]
     have : (1 - (p.1 : ℝ))*((1 : uI) : ℝ)+(p.1 : ℝ)*1=1:=by simp
     rw [this,Q2 le_rfl,hbase_one]⟩⟩
  continuous_toFun:=by
   have hunc : Continuous (fun q : (uI×HP f g)×uI =>
     basePath q.1.2 (Q0 ((1 - (q.1.1 : ℝ))*(reparam0 q.2 : ℝ)+(q.1.1 : ℝ)*(q.2 : ℝ)))) :=
    hbase_cont.comp ((cS.comp cF).prodMk
     (Q3.comp
      (((cK.sub (cV.comp (cF.comp cF))).mul
        (cV.comp (reparam0.continuous.comp cS))).add
       ((cV.comp (cF.comp cF)).mul
        (cV.comp cS)))))
   exact cMk
    (((rA.continuous.comp (iA.continuous.comp (cF.comp (cF.comp (cV.comp cS))))).prodMk
     (rB.continuous.comp (iB.continuous.comp (cS.comp (cF.comp (cV.comp cS)))))).prodMk
     (ContinuousMap.curry ⟨_,hunc⟩).continuous) _
  map_zero_left z:=by
   apply sEx;refine Prod.ext rfl ?_
   apply ContinuousMap.ext;intro t
   change basePath z (Q0 ((1 - (0 : ℝ))*(reparam0 t : ℝ)+(0 : ℝ)*(t : ℝ)))=stage1Path 1 z t
   rw [hreparam0_eq z t]
   congr 1;apply sEx
   rw [sub_zero,one_mul,zero_mul,add_zero,Qd (reparam0 t).2.1 (reparam0 t).2.2]
  map_one_left z:=by
   apply sEx;refine Prod.ext rfl ?_
   apply ContinuousMap.ext;intro t
   change basePath z (Q0 ((1 - (1 : ℝ))*(reparam0 t : ℝ)+(1 : ℝ)*(t : ℝ)))=basePath z t
   congr 1;apply sEx
   rw [sub_self,zero_mul,zero_add,one_mul,Qd t.2.1 t.2.2]
 }
 let stage3Path (u : uI) (z : HP f g) : C(uI,C) :=
  let p1 : C(uI,C):=⟨fun s=>f (HA (Q0 ((u : ℝ)+(1 - (u : ℝ))*(s : ℝ)),z.1.1.1)),
   f.hom.continuous.comp (HA.continuous.comp
    ((Q3.comp (cK.add (cK.mul cV))).prodMk cK))⟩
  let p3 : C(uI,C):=⟨fun s=>g (HB (Q0 ((u : ℝ)+(1 - (u : ℝ))*(unitInterval.symm s : ℝ)),z.1.1.2)),
   g.hom.continuous.comp (HB.continuous.comp
    ((Q3.comp (cK.add (cK.mul (cV.comp unitInterval.continuous_symm)))).prodMk cK))⟩
  have h23 : z.1.2 1=p3 0:=by
   change z.1.2 1=g (HB (Q0 ((u : ℝ)+(1 - (u : ℝ))*(unitInterval.symm 0 : ℝ)),z.1.1.2))
   rw [unitInterval.symm_zero,z.2.2]
   have : (u : ℝ)+(1 - (u : ℝ))*((1 : uI) : ℝ)=1:=by simp
   rw [this,Q2 le_rfl,HB.apply_one];rfl
  let p23:=Qt z.1.2 p3 h23
  have h123 : p1 1=p23 0:=by
   rw [Qm]
   change f (HA (Q0 ((u : ℝ)+(1 - (u : ℝ))*1),z.1.1.1))=z.1.2 0
   have : (u : ℝ)+(1 - (u : ℝ))*1=1:=by ring
   rw [this,Q2 le_rfl,HA.apply_one,z.2.1];rfl
  Qt p1 p23 h123
 have hstage3_cont : Continuous (fun p : (uI×HP f g)×uI =>
   stage3Path p.1.1 p.1.2 p.2):=by
  have hp1 : Continuous (fun p : (uI×HP f g)×uI =>
    f (HA (Q0 ((p.1.1 : ℝ)+(1 - (p.1.1 : ℝ))*(p.2 : ℝ)),p.1.2.1.1.1))) :=
   f.hom.continuous.comp (HA.continuous.comp
    ((Q3.comp
     ((cV.comp (cF.comp cF)).add
      ((cK.sub (cV.comp (cF.comp cF))).mul
       (cV.comp cS)))).prodMk
     (cF.comp (cF.comp (cV.comp (cS.comp cF))))))
  have hp2 : Continuous (fun p : (uI×HP f g)×uI =>
    p.1.2.1.2 p.2) :=
   continuous_eval.comp ((cS.comp (cV.comp (cS.comp cF))).prodMk cS)
  have hp3 : Continuous (fun p : (uI×HP f g)×uI =>
    g (HB (Q0 ((p.1.1 : ℝ)+(1 - (p.1.1 : ℝ))*(unitInterval.symm p.2 : ℝ)),p.1.2.1.1.2))) :=
   g.hom.continuous.comp (HB.continuous.comp
    ((Q3.comp
     ((cV.comp (cF.comp cF)).add
      ((cK.sub (cV.comp (cF.comp cF))).mul
       (cV.comp (unitInterval.continuous_symm.comp cS))))).prodMk
     (cS.comp (cF.comp (cV.comp (cS.comp cF))))))
  let p23fun (p : uI×HP f g) : C(uI,C) :=
   Qt p.2.1.2
    ⟨fun s=>g (HB (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(unitInterval.symm s : ℝ)),p.2.1.1.2)),
     g.hom.continuous.comp (HB.continuous.comp
      ((Q3.comp (cK.add (cK.mul (cV.comp unitInterval.continuous_symm)))).prodMk cK))⟩
    (by
     change p.2.1.2 1=g (HB (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(unitInterval.symm 0 : ℝ)),p.2.1.1.2))
     rw [unitInterval.symm_zero,p.2.2.2]
     have : (p.1 : ℝ)+(1 - (p.1 : ℝ))*((1 : uI) : ℝ)=1:=by simp
     rw [this,Q2 le_rfl,HB.apply_one];rfl)
  have hp23 : Continuous (fun q : (uI×HP f g)×uI =>
    p23fun q.1 q.2) :=
   Qk
    (fun p : uI×HP f g=>p.2.1.2)
    (fun p : uI×HP f g =>
     ⟨fun s=>g (HB (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(unitInterval.symm s : ℝ)),p.2.1.1.2)),
      g.hom.continuous.comp (HB.continuous.comp
       ((Q3.comp (cK.add (cK.mul (cV.comp unitInterval.continuous_symm)))).prodMk cK))⟩)
    (fun p=>by
     change p.2.1.2 1=g (HB (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(unitInterval.symm 0 : ℝ)),p.2.1.1.2))
     rw [unitInterval.symm_zero,p.2.2.2]
     have : (p.1 : ℝ)+(1 - (p.1 : ℝ))*((1 : uI) : ℝ)=1:=by simp
     rw [this,Q2 le_rfl,HB.apply_one];rfl)
    hp2 hp3
  exact Qk
   (fun p : uI×HP f g =>
    ⟨fun s=>f (HA (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(s : ℝ)),p.2.1.1.1)),
     f.hom.continuous.comp (HA.continuous.comp
      ((Q3.comp (cK.add (cK.mul cV))).prodMk cK))⟩)
   p23fun
   (fun p=>by
    dsimp only [p23fun];rw [Qm]
    change f (HA (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*1),p.2.1.1.1))=p.2.1.2 0
    have : (p.1 : ℝ)+(1 - (p.1 : ℝ))*1=1:=by ring
    rw [this,Q2 le_rfl,HA.apply_one,p.2.2.1];rfl)
   hp1 hp23
 let stage3End : C(HP f g,HP f g) :=
  ⟨fun z=>⟨((z.1.1.1,z.1.1.2),stage3Path 1 z),⟨by
    rw [Qm]
    change f (HA (Q0 ((1 : ℝ)+(1 - 1)*0),z.1.1.1))=f z.1.1.1
    rw [Q2 (by norm_num),HA.apply_one];rfl,by
    rw [Qn,Qn]
    change g (HB (Q0 ((1 : ℝ)+(1 - 1)*_),z.1.1.2))=g z.1.1.2
    rw [sub_self,zero_mul,add_zero,Q2 le_rfl,HB.apply_one];rfl⟩⟩,
   cMk
    (((cF.comp (cF.comp cV)).prodMk
     (cS.comp (cF.comp cV))).prodMk
     ((ContinuousMap.curry ⟨_,hstage3_cont⟩).continuous.comp (cK.prodMk cI))) _⟩
 let H3 : cH stage2End stage3End:={
  toFun p:=⟨((HA (p.1,p.2.1.1.1),HB (p.1,p.2.1.1.2)),stage3Path p.1 p.2),⟨by
    rw [Qm]
    change f (HA (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*0),p.2.1.1.1))=f (HA (p.1,p.2.1.1.1))
    refine cA (fun s=>f (HA (s,p.2.1.1.1))) (sEx ?_)
    rw [mul_zero,add_zero,Qd p.1.2.1 p.1.2.2],by
    rw [Qn,Qn]
    change g (HB (Q0 ((p.1 : ℝ)+(1 - (p.1 : ℝ))*(unitInterval.symm 1 : ℝ)),p.2.1.1.2)) =
     g (HB (p.1,p.2.1.1.2))
    refine cA (fun s=>g (HB (s,p.2.1.1.2))) (sEx ?_)
    rw [unitInterval.symm_one];simp [Qd p.1.2.1 p.1.2.2]⟩⟩
  continuous_toFun:=cMk
   (((HA.continuous.comp (cF.prodMk (cF.comp (cF.comp (cV.comp cS))))).prodMk
    (HB.continuous.comp (cF.prodMk (cS.comp (cF.comp (cV.comp cS)))))).prodMk
    (ContinuousMap.curry ⟨_,hstage3_cont⟩).continuous) _
  map_zero_left z:=by
   apply sEx
   apply Prod.ext
   ·apply Prod.ext
    ·change HA (0,z.1.1.1)=rA (iA z.1.1.1);rw [HA.apply_zero];rfl
    ·change HB (0,z.1.1.2)=rB (iB z.1.1.2);rw [HB.apply_zero];rfl
   ·apply ContinuousMap.ext;intro t
    change (if (t : ℝ)≤ 1 / 2 then f (HA (Q0 ((0 : ℝ)+(1 - (0 : ℝ))*_),_))
        else if _ then z.1.2 _
        else g (HB (Q0 ((0 : ℝ)+(1 - (0 : ℝ))*_),_))) =
     (if (t : ℝ)≤ 1 / 2 then f (HA (_,_)) else if _ then z.1.2 _ else g (HB (_,_)))
    split_ifs
    ·refine cA (fun s=>f (HA (s,z.1.1.1))) (sEx ?_)
     rw [sub_zero,zero_add,one_mul,Qd (Q0 _).2.1 (Q0 _).2.2]
    ·rfl
    ·refine cA (fun s=>g (HB (s,z.1.1.2))) (sEx ?_)
     rw [sub_zero,zero_add,one_mul,Qd (unitInterval.symm _).2.1 (unitInterval.symm _).2.2]
  map_one_left z:=by
   apply sEx
   apply Prod.ext
   ·apply Prod.ext
    ·change HA (1,z.1.1.1)=z.1.1.1;exact HA.apply_one _
    ·change HB (1,z.1.1.2)=z.1.1.2;exact HB.apply_one _
   ·rfl
 }
 let reparam1 : C(uI,uI) :=
  let c0 : C(uI,uI):=⟨fun _=>0,cK⟩
  let c1 : C(uI,uI):=⟨fun _=>1,cK⟩
  let cid : C(uI,uI):=⟨fun t=>t,cI⟩
  Qt c0
   (Qt cid c1 rfl)
   (by rw [Qm];rfl)
 have hreparam1_eq (z : HP f g) (t : uI) :
   stage3Path 1 z t=z.1.2 (reparam1 t):=by
  change (if (t : ℝ)≤ 1 / 2 then f (HA (Q0 ((1 : ℝ)+(1 - 1)*_),z.1.1.1))
      else if _ then z.1.2 _
      else g (HB (Q0 ((1 : ℝ)+(1 - 1)*_),z.1.1.2))) =
   z.1.2 (if (t : ℝ)≤ 1 / 2 then 0 else if _ then _ else 1)
  split_ifs
  ·rw [sub_self,zero_mul,add_zero,Q2 le_rfl,HA.apply_one];exact z.2.1.symm
  ·rfl
  ·rw [sub_self,zero_mul,add_zero,Q2 le_rfl,HB.apply_one];exact z.2.2.symm
 let H4 : cH stage3End (cId _):={
  toFun p :=
   let qpath : C(uI,C):=⟨fun t =>
     p.2.1.2 (Q0 ((1 - (p.1 : ℝ))*(reparam1 t : ℝ)+(p.1 : ℝ)*(t : ℝ))),
    p.2.1.2.continuous.comp (Q3.comp
     ((cK.mul (cV.comp reparam1.continuous)).add
      (cK.mul cV)))⟩
   ⟨((p.2.1.1.1,p.2.1.1.2),qpath),⟨by
     have hr0 : reparam1 0=0:=by rw [Qm];rfl
     change p.2.1.2 (Q0 ((1 - (p.1 : ℝ))*(reparam1 0 : ℝ)+(p.1 : ℝ)*0))=f p.2.1.1.1
     rw [hr0];simp [Q4 le_rfl,p.2.2.1],by
     have hr1 : reparam1 1=1:=by
      simp [reparam1,Qn]
     change p.2.1.2 (Q0 ((1 - (p.1 : ℝ))*(reparam1 1 : ℝ)+(p.1 : ℝ)*1))=g p.2.1.1.2
     rw [hr1]
     have : (1 - (p.1 : ℝ))*((1 : uI) : ℝ)+(p.1 : ℝ)*1=1:=by simp
     rw [this,Q2 le_rfl,p.2.2.2]⟩⟩
  continuous_toFun:=by
   have hunc : Continuous (fun q : (uI×HP f g)×uI =>
     q.1.2.1.2 (Q0 ((1 - (q.1.1 : ℝ))*(reparam1 q.2 : ℝ)+(q.1.1 : ℝ)*(q.2 : ℝ)))) :=
    continuous_eval.comp
     ((cS.comp (cV.comp (cS.comp cF))).prodMk
      (Q3.comp
       (((cK.sub (cV.comp (cF.comp cF))).mul
         (cV.comp (reparam1.continuous.comp cS))).add
        ((cV.comp (cF.comp cF)).mul
         (cV.comp cS)))))
   exact cMk
    (((cF.comp (cF.comp (cV.comp cS))).prodMk
     (cS.comp (cF.comp (cV.comp cS)))).prodMk
     (ContinuousMap.curry ⟨_,hunc⟩).continuous) _
  map_zero_left z:=by
   apply sEx;refine Prod.ext rfl ?_
   apply ContinuousMap.ext;intro t
   change z.1.2 (Q0 ((1 - (0 : ℝ))*(reparam1 t : ℝ)+(0 : ℝ)*(t : ℝ)))=stage3Path 1 z t
   rw [hreparam1_eq z t]
   congr 1;apply sEx
   rw [sub_zero,one_mul,zero_mul,add_zero,Qd (reparam1 t).2.1 (reparam1 t).2.2]
  map_one_left z:=by
   apply sEx;refine Prod.ext rfl ?_
   apply ContinuousMap.ext;intro t
   change z.1.2 (Q0 ((1 - (1 : ℝ))*(reparam1 t : ℝ)+(1 : ℝ)*(t : ℝ)))=z.1.2 t
   congr 1;apply sEx
   rw [sub_self,zero_mul,zero_add,one_mul,Qd t.2.1 t.2.2]
 }
 exact ⟨((H1.trans H2).trans H3).trans H4⟩
end
section
lemma Qu {ι : Type*} {E : ι→ Type*} [∀ i,NormedAddCommGroup (E i)] (i : ι) :
  Continuous (fun v : lp E ⊤=>(v : ∀ j,E j) i):=by
 rw [Metric.continuous_iff]
 intro v ε hε
 refine ⟨ε,hε,fun w hw=>?_⟩
 rw [dist_eq_norm] at hw ⊢
 calc
  ‖(w : ∀ j,E j) i - (v : ∀ j,E j) i‖=‖((w - v : lp E ⊤) : ∀ j,E j) i‖:=rfl
  _≤ ‖w - v‖:=lp.norm_apply_le_norm (by simp) (w - v) i
  _< ε:=hw
lemma Zb {ι : Type*} [DecidableEq ι] {E : ι→ Type*}
  [∀ i,NormedAddCommGroup (E i)] (i : ι) :
  Continuous (lp.single (E:=E) ⊤ i):=by
 rw [Metric.continuous_iff]
 intro x ε hε
 refine ⟨ε,hε,fun y hy=>?_⟩
 rw [dist_eq_norm] at hy ⊢
 have hsub : lp.single (E:=E) ⊤ i y - lp.single (E:=E) ⊤ i x=lp.single (E:=E) ⊤ i (y - x):=by
  ext j
  by_cases h : j=i
  ·subst h;simp [lp.single_apply]
  ·simp [lp.single_apply,h]
 rw [hsub,lp.norm_single (by simp)]
 exact hy
lemma QD {ι : Type*} [DecidableEq ι] {X : Type*} [NormedAddCommGroup X]
  (α β : ι) (x : X) :
  ((lp.single (E:=fun _ : ι=>X) ⊤ α x : lp (fun _ : ι=>X) ⊤) : ι→ X) β =
   if β=α then x else 0:=by
 change (lp.single (E:=fun _ : ι=>X) ⊤ α x : ∀ _ : ι,X) β=_
 rw [lp.single_apply,Pi.single_apply]
lemma Q20 {X Y : Type*} [tSp X] [tSp Y]
  {U : Set Y} (hU : IsOpen U) {F : X×uI→ Y} (hF : Continuous F) :
  IsOpen { x : X | ∀ t : uI,F (x,t)∈U }:=by
 rw [isOpen_iff_mem_nhds]
 intro x hx
 have hsub : {x}×ˢ(sU : Set uI)⊆F ⁻¹' U:=by
  rintro ⟨x',t⟩ ⟨hx',_⟩
  have hx'' : x'=x:=Set.mem_singleton_iff.mp hx'
  subst hx''
  exact hx t
 obtain ⟨V,W,hV,_,hxV,hW,hVW⟩ :=
  generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hF) hsub
 refine Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) ?_
 intro x' hx' t
 exact hVW ⟨hx',hW (sUn t)⟩
end
section
variable {K : Type u} [tSp K] [Topology.CWComplex (sU : Set K)]
def Qb (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] (n : ℕ) : Set K :=
 ⋃ (m : ℕ) (_ : m≤ n) (j : cwC K m),
  cwK K m j
lemma Q1 {m n : ℕ} (hmn : m≤ n)
  (j : cwC K m) :
  cwK K m j⊆Qb K n:=by
 intro x hx
 exact sIU.mpr ⟨m,sIU.mpr ⟨hmn,sIU.mpr ⟨j,hx⟩⟩⟩
lemma Xh {m n : ℕ} (hmn : m≤ n) : Qb K m⊆Qb K n:=by
 intro x hx
 rcases sIU.mp hx with ⟨k,hk⟩
 rcases sIU.mp hk with ⟨hkm,hk'⟩
 exact sIU.mpr ⟨k,sIU.mpr ⟨hkm.trans hmn,hk'⟩⟩
lemma ZL :
  ∀ (m : ℕ) (j : cwC K m),
   cwK K m j ⊆
    ⋃ (k : ℕ) (_ : k≤ m) (i : cwC K k),
     cwO K k i:=by
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro j x hx
  rcases hx with ⟨v,hv,rfl⟩
  by_cases hlt : v∈mB (0 : Fin m→ ℝ) 1
  ·exact sIU.mpr ⟨m,sIU.mpr ⟨le_rfl,sIU.mpr ⟨j,⟨v,hlt,rfl⟩⟩⟩⟩
  ·have hsph : v∈mS (0 : Fin m→ ℝ) 1:=by
    rw [mSm]
    rw [mCm] at hv
    rw [mBm,not_lt] at hlt
    exact le_antisymm hv hlt
   obtain ⟨I,hI⟩:=cwMT K m j
   have hmem:=hI hsph
   rcases sIU.mp hmem with ⟨k,hk⟩
   rcases sIU.mp hk with ⟨hkm,hk'⟩
   rcases sIU.mp hk' with ⟨i,hi⟩
   rcases sIU.mp hi with ⟨_,hxi⟩
   have hsub:=ih k hkm i hxi
   rcases sIU.mp hsub with ⟨r,hr⟩
   rcases sIU.mp hr with ⟨hrk,hr'⟩
   exact sIU.mpr ⟨r,sIU.mpr ⟨hrk.trans (le_of_lt hkm),hr'⟩⟩
lemma Xd (n : ℕ) :
  Qb K n =
   ⋃ (m : ℕ) (_ : m≤ n) (j : cwC K m),
    cwO K m j:=by
 apply Set.Subset.antisymm
 ·intro x hx
  rcases sIU.mp hx with ⟨m,hm⟩
  rcases sIU.mp hm with ⟨hmn,hm'⟩
  rcases sIU.mp hm' with ⟨j,hj⟩
  have hsub:=ZL m j hj
  rcases sIU.mp hsub with ⟨k,hk⟩
  rcases sIU.mp hk with ⟨hkm,hk'⟩
  exact sIU.mpr ⟨k,sIU.mpr ⟨hkm.trans hmn,hk'⟩⟩
 ·intro x hx
  rcases sIU.mp hx with ⟨m,hm⟩
  rcases sIU.mp hm with ⟨hmn,hm'⟩
  rcases sIU.mp hm' with ⟨j,hj⟩
  exact Q1 hmn j (Topology.RelCWComplex.openCell_subset_closedCell (C:=(sU : Set K)) m j hj)
lemma Qc {n m : ℕ} (hnm : n< m)
  (j : cwC K m) :
  Disjoint (cwO K m j) (Qb K n):=by
 rw [Xd,sDL]
 intro x hxm hxn
 rcases sIU.mp hxn with ⟨k,hk⟩
 rcases sIU.mp hk with ⟨hkn,hk'⟩
 rcases sIU.mp hk' with ⟨i,hxk⟩
 have hne : (⟨m,j⟩ : Σ r,cwC K r)≠⟨k,i⟩:=by
  intro h
  have : m=k:=cA Sigma.fst h
  omega
 have hdisj:=cwPD K
  (sUn ⟨m,j⟩) (sUn ⟨k,i⟩) hne
 exact sDL.mp hdisj hxm hxk
lemma Qi (n : ℕ) (x : Qb K (n+1)) (hnot : x.1∉Qb K n) :
  ∃ (α : cwC K (n+1)) (v : Fin (n+1)→ ℝ),
   v∈mB (0 : Fin (n+1)→ ℝ) 1 ∧
   cwM K (n+1) α v=x.1:=by
 rcases x with ⟨x,hx⟩
 rw [Xd] at hx
 rcases sIU.mp hx with ⟨m,hm⟩
 rcases sIU.mp hm with ⟨hmle,hm'⟩
 rcases sIU.mp hm' with ⟨α,⟨v,hv,rfl⟩⟩
 have hm_eq : m=n+1:=by
  by_contra hne
  have hle : m≤ n:=by omega
  exact hnot (Q1 hle α ⟨v,bSC hv,rfl⟩)
 subst hm_eq
 exact ⟨α,v,hv,rfl⟩
lemma Xu (n : ℕ) (α : cwC K (n+1))
  (v : Fin (n+1)→ ℝ) (hv : v∈mS (0 : Fin (n+1)→ ℝ) 1) :
  cwM K (n+1) α v∈Qb K n:=by
 obtain ⟨I,hI⟩:=cwMT K (n+1) α
 have hmem:=hI hv
 rcases sIU.mp hmem with ⟨k,hk⟩
 rcases sIU.mp hk with ⟨hkm,hk'⟩
 rcases sIU.mp hk' with ⟨j,hj⟩
 rcases sIU.mp hj with ⟨_,hxj⟩
 exact Q1 (Nat.le_of_lt_succ hkm) j hxj
variable [T2Space K]
lemma Xk (A : Set K) (n : ℕ) (hAsub : A⊆Qb K n)
  (hA_le : ∀ (m : ℕ) (_ : m≤ n) (j : cwC K m),
   IsClosed (A∩cwK K m j)) :
  IsClosed A:=by
 refine Topology.CWComplex.closed' (C:=(sU : Set K)) A (Set.subset_univ _) ?_
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro j
  change IsClosed (A∩cwK K m j)
  by_cases hmn : m≤ n
  ·exact hA_le m hmn j
  ·have hnm : n< m:=Nat.lt_of_not_le hmn
   obtain ⟨I,hI⟩:=cwMT K m j
   let F : Set K:=⋃ (k : ℕ) (_ : k< m) (i∈I k),
    cwK K k i
   have hsub : A∩cwK K m j⊆F:=by
    rintro x ⟨hxA,⟨v,hv,rfl⟩⟩
    have hnotball : v∉mB (0 : Fin m→ ℝ) 1:=fun hball =>
     sDL.mp (Qc hnm j) ⟨v,hball,rfl⟩ (hAsub hxA)
    have hsph : v∈mS (0 : Fin m→ ℝ) 1:=by
     rw [mSm]
     rw [mCm] at hv
     rw [mBm,not_lt] at hnotball
     exact le_antisymm hv hnotball
    exact hI hsph
   have heq : A∩cwK K m j =
     (⋃ (k : Fin m),⋃ (i : I k.val),
      (A∩cwK K k.val i.val)) ∩
     cwK K m j:=by
    ext x
    simp only [sIn,sIU,Subtype.exists]
    constructor
    ·rintro ⟨hxA,hxm⟩
     have hxF:=hsub ⟨hxA,hxm⟩
     rcases sIU.mp hxF with ⟨k,hk⟩
     rcases sIU.mp hk with ⟨hkm,hk'⟩
     rcases sIU.mp hk' with ⟨i,hi⟩
     rcases sIU.mp hi with ⟨hiI,hxk⟩
     exact ⟨⟨⟨k,hkm⟩,i,hiI,hxA,hxk⟩,hxm⟩
    ·rintro ⟨⟨⟨k,_⟩,i,_,hxA,_⟩,hxm⟩
     exact ⟨hxA,hxm⟩
   rw [heq]
   refine IsClosed.inter ?_ (Topology.RelCWComplex.isClosed_closedCell (C:=(sU : Set K)))
   refine isClosed_iUnion_of_finite fun k=>?_
   have : Finite (I k.val):=(I k.val).finite_toSet
   exact isClosed_iUnion_of_finite fun i=>ih k.val k.isLt i.val
lemma Q4g (n : ℕ) : IsClosed (Qb K n):=by
 refine Xk (Qb K n) n Set.Subset.rfl fun m hmn j=>?_
 rw [Set.inter_eq_right.mpr (Q1 hmn j)]
 exact Topology.RelCWComplex.isClosed_closedCell (C:=(sU : Set K))
lemma ZU {Y : Type*} [tSp Y] (n : ℕ) (f : Qb K n→ Y)
  (h : ∀ (m : ℕ) (hmn : m≤ n) (j : cwC K m),
   Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    f ⟨cwM K m j v.1,
     Q1 hmn j ⟨v.1,v.2,rfl⟩⟩)) :
  Continuous f:=by
 rw [continuous_iff_isClosed]
 intro C hC
 have hcl_K : IsClosed ((Subtype.val : Qb K n→ K) '' (f ⁻¹' C)):=by
  refine Xk _ n (by rintro _ ⟨x,_,rfl⟩;exact x.2) fun m hmn j=>?_
  let S : Set (mCB (0 : Fin m→ ℝ) 1) :=
   (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    f ⟨cwM K m j v.1,
     Q1 hmn j ⟨v.1,v.2,rfl⟩⟩) ⁻¹' C
  have hS_closed : IsClosed S:=hC.preimage (h m hmn j)
  have : CompactSpace (mCB (0 : Fin m→ ℝ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hS_compact : IsCompact S:=hS_closed.isCompact
  have hcont_map : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    cwM K m j v.1) :=
   cDR.mp (cwCO K m j)
  have himg : IsClosed ((fun v : mCB (0 : Fin m→ ℝ) 1 =>
    cwM K m j v.1) '' S) :=
   (hS_compact.image hcont_map).isClosed
  convert himg using 1
  ext x
  simp only [sIn,sIm,sPe,Subtype.exists]
  constructor
  ·rintro ⟨⟨y,hy,hyC,rfl⟩,⟨v,hv,hvy⟩⟩
   refine ⟨v,hv,?_,hvy⟩
   change f ⟨cwM K m j v,
     Q1 hmn j ⟨v,hv,rfl⟩⟩∈C
   have heq : (⟨cwM K m j v,
     Q1 hmn j ⟨v,hv,rfl⟩⟩ : Qb K n)=⟨y,hy⟩:=sEx hvy
   rwa [heq]
  ·rintro ⟨v,hv,hvC,rfl⟩
   exact ⟨⟨_,Q1 hmn j ⟨v,hv,rfl⟩,hvC,rfl⟩,⟨v,hv,rfl⟩⟩
 have hpre : IsClosed ((Subtype.val : Qb K n→ K) ⁻¹' ((Subtype.val : Qb K n→ K) '' (f ⁻¹' C))) :=
  hcl_K.preimage cV
 convert hpre using 1
 ext x
 simp
lemma Q1k {Y : Type*} [tSp Y] (f : K→ Y)
  (h : ∀ (m : ℕ) (j : cwC K m),
   Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    f (cwM K m j v.1))) :
  Continuous f:=by
 rw [continuous_iff_isClosed]
 intro C hC
 refine Topology.CWComplex.closed' (C:=(sU : Set K)) (f ⁻¹' C) (Set.subset_univ _) fun m j=>?_
 let S : Set (mCB (0 : Fin m→ ℝ) 1) :=
  (fun v : mCB (0 : Fin m→ ℝ) 1 =>
   f (cwM K m j v.1)) ⁻¹' C
 have hS_closed : IsClosed S:=hC.preimage (h m j)
 have : CompactSpace (mCB (0 : Fin m→ ℝ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
 have hS_compact : IsCompact S:=hS_closed.isCompact
 have hcont_map : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
   cwM K m j v.1) :=
  cDR.mp (cwCO K m j)
 have himg : IsClosed ((fun v : mCB (0 : Fin m→ ℝ) 1 =>
   cwM K m j v.1) '' S) :=
  (hS_compact.image hcont_map).isClosed
 convert himg using 1
 ext x
 simp only [sIn,sPe,sIm,Subtype.exists]
 constructor
 ·rintro ⟨hxC,⟨v,hv,rfl⟩⟩
  exact ⟨v,hv,hxC,rfl⟩
 ·rintro ⟨v,hv,hvC,rfl⟩
  exact ⟨hvC,⟨v,hv,rfl⟩⟩
lemma Xl {Y : Type*} [tSp Y] (n : ℕ)
  (H : uI×Qb K n→ Y)
  (h : ∀ (m : ℕ) (hmn : m≤ n) (j : cwC K m),
   Continuous (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
    H (p.2,⟨cwM K m j p.1.1,
     Q1 hmn j ⟨p.1.1,p.1.2,rfl⟩⟩))) :
  Continuous H:=by
 have hcur_pt : ∀ x : Qb K n,Continuous (fun t : uI=>H (t,x)):=by
  intro ⟨x,hx⟩
  rcases sIU.mp hx with ⟨m,hm⟩
  rcases sIU.mp hm with ⟨hmn,hm'⟩
  rcases sIU.mp hm' with ⟨j,⟨v,hv,rfl⟩⟩
  exact (h m hmn j).comp ((continuous_const (y:=(⟨v,hv⟩ : mCB (0 : Fin m→ ℝ) 1))).prodMk cI)
 let F : Qb K n→ C(uI,Y):=fun x=>⟨fun t=>H (t,x),hcur_pt x⟩
 have hF_cont : Continuous F:=by
  refine ZU n F fun m hmn j=>?_
  exact (ContinuousMap.curry ⟨_,h m hmn j⟩).continuous
 exact continuous_eval.comp ((hF_cont.comp cS).prodMk cF)
lemma Zi {Y : Type*} [tSp Y]
  (H : uI×K→ Y)
  (h : ∀ (m : ℕ) (j : cwC K m),
   Continuous (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
    H (p.2,cwM K m j p.1.1))) :
  Continuous H:=by
 have hcur_pt : ∀ x : K,Continuous (fun t : uI=>H (t,x)):=by
  intro x
  have hx : x∈⋃ m,⋃ j,↑(cwM K m j) '' mCB 0 1:=by
   rw [Topology.CWComplex.union' (C:=(sU : Set K))];exact sUn x
  rcases sIU.mp hx with ⟨m,hm⟩
  rcases sIU.mp hm with ⟨j,⟨v,hv,rfl⟩⟩
  exact (h m j).comp ((continuous_const (y:=(⟨v,hv⟩ : mCB (0 : Fin m→ ℝ) 1))).prodMk cI)
 let F : K→ C(uI,Y):=fun x=>⟨fun t=>H (t,x),hcur_pt x⟩
 have hF_cont : Continuous F:=by
  refine Q1k F fun m j=>?_
  exact (ContinuousMap.curry ⟨_,h m j⟩).continuous
 exact continuous_eval.comp ((hF_cont.comp cS).prodMk cF)
end
section
variable {K : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
theorem Q2y : XH (Qb K 0):=by
 classical
 have hdisc : DiscreteTopology (Qb K 0):=by
  rw [discreteTopology_iff_forall_isClosed]
  intro S
  have hcl_K : IsClosed ((Subtype.val : Qb K 0→ K) '' S):=by
   refine Xk _ 0 (by rintro _ ⟨x,_,rfl⟩;exact x.2) fun m hm0 j=>?_
   have hm : m=0:=Nat.le_zero.mp hm0
   subst hm
   have hsub_sing : (Subtype.val '' S∩cwK K 0 j).Subsingleton:=by
    rintro x ⟨_,⟨v₁,_,rfl⟩⟩ y ⟨_,⟨v₂,_,rfl⟩⟩
    have : v₁=v₂:=Subsingleton.elim v₁ v₂
    rw [this]
   exact hsub_sing.isClosed
  have hpre : IsClosed ((Subtype.val : Qb K 0→ K) ⁻¹' ((Subtype.val : Qb K 0→ K) '' S)) :=
   hcl_K.preimage cV
  convert hpre using 1
  ext x;simp
 let E:=lp (fun _ : Qb K 0=>ℝ) ⊤
 let U : Set E:={ v | ∃ x : Qb K 0,‖v - lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)‖< 1 / 3 }
 have hU_open : IsOpen U:=by
  have heq : U=⋃ x : Qb K 0,mB (lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)) (1 / 3):=by
   ext v
   simp only [U,Set.mem_ofPred_eq,sIU,mBm]
   exact ⟨fun ⟨x,hx⟩=>⟨x,by rwa [dist_eq_norm]⟩,fun ⟨x,hx⟩=>⟨x,by rwa [← dist_eq_norm]⟩⟩
  rw [heq]
  exact isOpen_iUnion fun _=>Metric.isOpen_ball
 have huniq : ∀ (v : E) (x y : Qb K 0),
   ‖v - lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)‖< 1 / 3 →
   ‖v - lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ y (1 : ℝ)‖< 1 / 3→ x=y:=by
  intro v x y hx hy
  by_contra hne
  let sx : E:=lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)
  let sy : E:=lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ y (1 : ℝ)
  have hdiff : ‖sx - sy‖< 2 / 3:=by
   have heq : sx - sy=(v - sy) - (v - sx):=by
    ext z
    change (sx : Qb K 0→ ℝ) z - (sy : Qb K 0→ ℝ) z =
     ((v : Qb K 0→ ℝ) z - (sy : Qb K 0→ ℝ) z) - ((v : Qb K 0→ ℝ) z - (sx : Qb K 0→ ℝ) z)
    ring
   rw [heq]
   calc
    ‖(v - sy) - (v - sx)‖≤ ‖v - sy‖+‖v - sx‖:=norm_sub_le _ _
    _< 1 / 3+1 / 3:=add_lt_add hy hx
    _=2 / 3:=by norm_num
  have h1 : (1 : ℝ)≤ ‖sx - sy‖:=by
   have hle:=lp.norm_apply_le_norm (by simp : (⊤ : ENNReal)≠0) (sx - sy) x
   have hval : ((sx - sy : E) : Qb K 0→ ℝ) x=1:=by
    change (sx : Qb K 0→ ℝ) x - (sy : Qb K 0→ ℝ) x=1
    dsimp only [sx,sy]
    rw [QD,QD,if_pos rfl,if_neg hne,sub_zero]
   rw [hval,norm_one] at hle
   exact hle
  linarith
 let i : C(Qb K 0,U) :=
  ⟨fun x=>⟨lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ),⟨x,by simp⟩⟩,continuous_of_discreteTopology⟩
 let rFun : U→ Qb K 0:=fun v=>v.2.choose
 have hr_cont : Continuous rFun:=by
  rw [continuous_iff_continuousAt]
  intro v
  let x:=v.2.choose
  have hx : ‖v.1 - lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)‖< 1 / 3:=v.2.choose_spec
  let N : Set U:=(Subtype.val : U→ E) ⁻¹' mB (lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)) (1 / 3)
  have hN_open : IsOpen N:=Metric.isOpen_ball.preimage cV
  have hvN : v∈N:=by
   change dist v.1 (lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ))< 1 / 3
   rwa [dist_eq_norm]
  have hconst : ∀ w∈N,rFun w=x:=fun w hw=>by
   have hw' : ‖w.1 - lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)‖< 1 / 3:=by
    change dist w.1 (lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ))< 1 / 3 at hw
    rwa [← dist_eq_norm]
   exact huniq w.1 w.2.choose x w.2.choose_spec hw'
  exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (hN_open.mem_nhds hvN) (fun w hw=>(hconst w hw).symm))
 let r : C(U,Qb K 0):=⟨rFun,hr_cont⟩
 have hri : r.comp i=cId (Qb K 0):=by
  apply ContinuousMap.ext;intro x
  exact huniq (lp.single (E:=fun _ : Qb K 0=>ℝ) ⊤ x (1 : ℝ)) (i x).2.choose x (i x).2.choose_spec (by simp)
 exact ⟨E,inferInstance,inferInstance,U,hU_open,i,r,⟨hri ▸ ContinuousMap.Homotopy.refl _⟩⟩
end
section
structure SuccData (K : Type u) [tSp K] [T2Space K]
  [Topology.CWComplex (sU : Set K)] (n : ℕ) where
 E : Type u
 hNE : NormedAddCommGroup E
 hSE : NormedSpace ℝ E
 U : Set E
 hU : IsOpen U
 i0 : C(Qb K n,U)
 r0 : C(U,Qb K n)
 H0 : cH (r0.comp i0) (cId (Qb K n))
local instance instNESuccData {K : Type u} [tSp K] [T2Space K]
  [Topology.CWComplex (sU : Set K)] {n : ℕ} (D : SuccData K n) : NormedAddCommGroup D.E:=D.hNE
local instance instSESuccData {K : Type u} [tSp K] [T2Space K]
  [Topology.CWComplex (sU : Set K)] {n : ℕ} (D : SuccData K n) : NormedSpace ℝ D.E:=D.hSE
variable {K : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)] {n : ℕ}
abbrev Qj (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] (n : ℕ) :=
 cwC K (n+1)
abbrev Q0h (D : SuccData K n) : Type u :=
 D.E×lp (fun _ : Qj K n=>ℝ) ⊤×lp (fun _ : Qj K n=>(Fin (n+1)→ ℝ)) ⊤
def Qo {n : ℕ} (v : Fin (n+1)→ ℝ) (hv : 0< ‖v‖) :
  mS (0 : Fin (n+1)→ ℝ) 1 :=
 ⟨‖v‖⁻¹•v,by
  rw [mSm,dZR,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (ne_of_gt hv)]⟩
lemma ZB {n : ℕ} (v : Fin (n+1)→ ℝ) (hv : 0< ‖v‖) :
  ‖(Qo v hv).1‖=1:=by
 have h:=mSm.mp (Qo v hv).2
 rwa [dZR] at h
lemma ZD {n : ℕ} (c : ℝ) (hc : 0< c) (v : Fin (n+1)→ ℝ) (hv : 0< ‖v‖) :
  Qo (c•v) (by rw [norm_smul,rNA,abs_of_pos hc];exact mul_pos hc hv) =
   Qo v hv:=by
 apply sEx
 change ‖c•v‖⁻¹•(c•v)=‖v‖⁻¹•v
 rw [norm_smul,rNA,abs_of_pos hc,mul_inv,smul_smul]
 have h1 : c⁻¹*‖v‖⁻¹*c=‖v‖⁻¹:=by field_simp [ne_of_gt hc]
 rw [h1]
def QP (α : Qj K n) (v : mCB (0 : Fin (n+1)→ ℝ) 1) : Qb K (n+1) :=
 ⟨cwM K (n+1) α v.1,
  Q1 (n:=n+1) le_rfl α ⟨v.1,v.2,rfl⟩⟩
omit [T2Space K] in
lemma Q0f (α : Qj K n) : Continuous (QP (K:=K) (n:=n) α) :=
 cMk
  (cDR.mp (cwCO K (n+1) α)) _
def QM (α : Qj K n) (u : mS (0 : Fin (n+1)→ ℝ) 1) : Qb K n :=
 ⟨cwM K (n+1) α u.1,Xu n α u.1 u.2⟩
omit [T2Space K] in
lemma Xf (α : Qj K n) : Continuous (QM (K:=K) (n:=n) α) :=
 cMk
  (cDR.mp
   ((cwCO K (n+1) α).mono sSC)) _
def QZ (x : Qb K n) : Qb K (n+1) :=
 ⟨x.1,Xh (Nat.le_succ n) x.2⟩
omit [T2Space K] in
lemma Xo : Continuous (QZ (K:=K) (n:=n)) :=
 cMk cV _
def XC (D : SuccData K n) : Set (Q0h D) :=
 {p |
  (IsEmpty (Qj K n) ∨
   ∃ (α₀ : Qj K n) (c : ℝ),c< 1 / 8∧∀ β,β≠α₀→ (p.2.1 : Qj K n→ ℝ) β≤ c) ∧
  (p.1∈D.U∨∃ α : Qj K n,(3 / 4 : ℝ)< (p.2.1 : Qj K n→ ℝ) α) ∧
  (∀ α : Qj K n,(1 / 8 : ℝ)≤ (p.2.1 : Qj K n→ ℝ) α→ (p.2.1 : Qj K n→ ℝ) α≤ (3 / 4 : ℝ) →
   p.1∈D.U∧∃ hz : 0< ‖(p.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖,
    ∀ s : uI,
     (1 - (s : ℝ))•(D.i0 (QM α (Qo ((p.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hz))).1 +
      (s : ℝ)•p.1∈D.U) }
lemma Q41 (D : SuccData K n) : IsOpen (XC D):=by
 let _:=D.hNE;let _:=D.hSE
 let ι:=Qj K n
 let F:=Q0h D
 rw [isOpen_iff_mem_nhds]
 intro p₀ ⟨hc1,hc2,hc3⟩
 have hV2_r : IsOpen { p : F | ∃ α : ι,(3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α }:=by
  have heq : { p : F | ∃ α : ι,(3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α } =
    ⋃ α : ι,{ p : F | (3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α }:=by ext p;simp
  rw [heq]
  exact isOpen_iUnion fun α=>isOpen_lt continuous_const ((Qu α).comp (cF.comp cS))
 have hV2 : IsOpen { p : F | p.1∈D.U∨∃ α : ι,(3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α } :=
  (D.hU.preimage cF).union hV2_r
 rcases hc1 with hEmp | ⟨α₀,c,hc_lt,hc_bound⟩
 ·exact Filter.mem_of_superset (hV2.mem_nhds hc2) fun p hp =>
   ⟨Or.inl hEmp,hp,fun α=>hEmp.elim α⟩
 ·let δ : ℝ:=(1 / 8 - c) / 2
  have hδ : 0< δ:=by dsimp only [δ];linarith
  let N1 : Set F:={ p | ‖p.2.1 - p₀.2.1‖< δ }
  have hN1_open : IsOpen N1 :=
   isOpen_lt ((cF.comp cS).sub cK).norm cK
  have hp₀N1 : p₀∈N1:=by change ‖p₀.2.1 - p₀.2.1‖< δ;rw [sub_self,norm_zero];exact hδ
  have hN1_c1 : ∀ p∈N1,∀ β : ι,β≠α₀→ (p.2.1 : ι→ ℝ) β≤ c+δ:=by
   intro p hp β hne
   have h1 : |(p.2.1 : ι→ ℝ) β - (p₀.2.1 : ι→ ℝ) β|≤ ‖p.2.1 - p₀.2.1‖ :=
    lp.norm_apply_le_norm (by simp : (⊤ : ENNReal)≠0) (p.2.1 - p₀.2.1) β
   have h2 : (p.2.1 : ι→ ℝ) β - (p₀.2.1 : ι→ ℝ) β≤ δ :=
    (le_abs_self _).trans (h1.trans (le_of_lt hp))
   linarith [hc_bound β hne]
  have hcd_lt : c+δ< 1 / 8:=by dsimp only [δ];linarith
  by_cases hα_in : (1 / 8 : ℝ)≤ (p₀.2.1 : ι→ ℝ) α₀∧(p₀.2.1 : ι→ ℝ) α₀≤ (3 / 4 : ℝ)
  ·obtain ⟨hp₀U,hz₀,hseg₀⟩:=hc3 α₀ hα_in.1 hα_in.2
   let Nz : Set F:={ p | 0< ‖(p.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀‖ }
   have hNz_open : IsOpen Nz :=
    isOpen_lt continuous_const (((Qu α₀).comp (cS.comp cS)).norm)
   have huv_cont : Continuous (fun q : Nz=>Qo ((q.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) q.2):=by
    refine cMk ?_ _
    have hz_cont : Continuous (fun q : Nz=>(q.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) :=
     (Qu α₀).comp (cS.comp (cS.comp cV))
    exact (hz_cont.norm.inv₀ (fun q=>ne_of_gt q.2)).smul hz_cont
   have hseg_open : IsOpen { q : Nz | ∀ s : uI,
     (1 - (s : ℝ))•(D.i0 (QM α₀ (Qo ((q.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) q.2))).1 +
      (s : ℝ)•q.1.1∈D.U } :=
    Q20 D.hU
     (((cK.sub (cV.comp cS)).smul
      (cV.comp (D.i0.continuous.comp ((Xf α₀).comp (huv_cont.comp cF))))).add
      ((cV.comp cS).smul (cF.comp (cV.comp cF))))
   let N3 : Set F:=Subtype.val '' { q : Nz | ∀ s : uI,
     (1 - (s : ℝ))•(D.i0 (QM α₀ (Qo ((q.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) q.2))).1 +
      (s : ℝ)•q.1.1∈D.U }
   have hN3_open : IsOpen N3:=hNz_open.isOpenMap_subtype_val _ hseg_open
   have hN_open:=((hN1_open.inter hV2).inter (D.hU.preimage cF)).inter hN3_open
   refine Filter.mem_of_superset (hN_open.mem_nhds ⟨⟨⟨hp₀N1,hc2⟩,hp₀U⟩,⟨⟨p₀,hz₀⟩,hseg₀,rfl⟩⟩) ?_
   rintro p ⟨⟨⟨hp1,hp2⟩,hpU⟩,⟨q,hq,rfl⟩⟩
   refine ⟨Or.inr ⟨α₀,c+δ,hcd_lt,hN1_c1 q.1 hp1⟩,hp2,fun α hα1 hα2=>?_⟩
   by_cases hα : α=α₀
   ·subst hα;exact ⟨hpU,q.2,hq⟩
   ·linarith [hN1_c1 q.1 hp1 α hα]
  ·let N3a : Set F:={ p | (p.2.1 : ι→ ℝ) α₀< 1 / 8 }
   let N3b : Set F:={ p | (3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α₀ }
   have hN3_open : IsOpen (N3a∪N3b) :=
    (isOpen_lt ((Qu α₀).comp (cF.comp cS)) cK).union
     (isOpen_lt continuous_const ((Qu α₀).comp (cF.comp cS)))
   have hp₀N3 : p₀∈N3a∪N3b:=by
    change (p₀.2.1 : ι→ ℝ) α₀< 1 / 8∨(3 / 4 : ℝ)< (p₀.2.1 : ι→ ℝ) α₀
    by_contra hnot;push Not at hnot;exact hα_in hnot
   refine Filter.mem_of_superset (((hN1_open.inter hV2).inter hN3_open).mem_nhds ⟨⟨hp₀N1,hc2⟩,hp₀N3⟩) ?_
   rintro p ⟨⟨hp1,hp2⟩,hp3⟩
   refine ⟨Or.inr ⟨α₀,c+δ,hcd_lt,hN1_c1 p hp1⟩,hp2,fun α hα1 hα2=>?_⟩
   by_cases hα : α=α₀
   ·subst hα
    rcases hp3 with hlt | hgt
    ·change (p.2.1 : ι→ ℝ) α< 1 / 8 at hlt;linarith
    ·change (3 / 4 : ℝ)< (p.2.1 : ι→ ℝ) α at hgt;linarith
   ·linarith [hN1_c1 p hp1 α hα]
def QK (D : SuccData K n) (α : Qj K n) (v : Fin (n+1)→ ℝ) : D.E :=
 if hv : (1 / 8 : ℝ)< ‖v‖ then
  min 1 (8*(‖v‖ - 1 / 8))•(D.i0 (QM α (Qo v (by linarith)))).1
 else 0
lemma Q2b (D : SuccData K n) (α : Qj K n) : Continuous (QK D α):=by
 rw [continuous_iff_continuousAt]
 intro v
 by_cases hv : (1 / 8 : ℝ)< ‖v‖
 ·let N : Set (Fin (n+1)→ ℝ):={ w | (1 / 8 : ℝ)< ‖w‖ }
  have hN_open : IsOpen N:=isOpen_lt cK continuous_norm
  have huv : Continuous (fun w : N=>Qo w.1 (by have:=w.2;change (1 / 8 : ℝ)< ‖w.1‖ at this;linarith)) :=
   cMk
    (((cV.norm).inv₀ (fun w=>by have:=w.2;change (1 / 8 : ℝ)< ‖w.1‖ at this;linarith)).smul
     cV) _
  have hcont_c : Continuous (fun w : N =>
    min (1 : ℝ) (8*(‖w.1‖ - 1 / 8)) •
     (D.i0 (QM α (Qo w.1 (by have:=w.2;change (1 / 8 : ℝ)< ‖w.1‖ at this;linarith)))).1) :=
   (cK.min (cK.mul (cV.norm.sub cK))).smul
    (cV.comp (D.i0.continuous.comp ((Xf α).comp huv)))
  have hcont_on : ContinuousOn (QK D α) N:=by
   rw [cDR]
   have heq : N.domRestrict (QK D α)=fun w : N =>
     min (1 : ℝ) (8*(‖w.1‖ - 1 / 8)) •
      (D.i0 (QM α (Qo w.1 (by have:=w.2;change (1 / 8 : ℝ)< ‖w.1‖ at this;linarith)))).1:=by
    funext ⟨w,hw⟩
    have hw' : (1 / 8 : ℝ)< ‖w‖:=hw
    dsimp only [Set.domRestrict,QK];rw [dif_pos hw']
   exact heq ▸ hcont_c
  exact hcont_on.continuousAt (hN_open.mem_nhds hv)
 ·by_cases hlt : ‖v‖< 1 / 8
  ·let N : Set (Fin (n+1)→ ℝ):={ w | ‖w‖< 1 / 8 }
   have hN_open : IsOpen N:=isOpen_lt continuous_norm cK
   refine (continuousAt_const (y:=(0 : D.E))).congr
    (Filter.eventuallyEq_of_mem (hN_open.mem_nhds hlt) fun w hw=>?_)
   have hnot : ¬ (1 / 8 : ℝ)< ‖w‖:=by change ‖w‖< 1 / 8 at hw;linarith
   dsimp only [QK];rw [dif_neg hnot]
  ·have heq18 : ‖v‖=1 / 8:=by linarith
   have hbdd : ∃ M : ℝ,0< M∧∀ u : mS (0 : Fin (n+1)→ ℝ) 1,‖(D.i0 (QM α u)).1‖≤ M:=by
    by_cases hne : (mS (0 : Fin (n+1)→ ℝ) 1).Nonempty
    ·have : CompactSpace (mS (0 : Fin (n+1)→ ℝ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
     have hcont_n : Continuous (fun u : mS (0 : Fin (n+1)→ ℝ) 1=>‖(D.i0 (QM α u)).1‖) :=
      (cV.comp (D.i0.continuous.comp (Xf α))).norm
     obtain ⟨M,hM⟩:=IsCompact.exists_bound_of_continuousOn isCompact_univ hcont_n.continuousOn
     exact ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun u =>
      (le_abs_self _).trans ((hM u (sUn u)).trans (le_max_left _ _))⟩
    ·exact ⟨1,zero_lt_one,fun u=>(hne ⟨u.1,u.2⟩).elim⟩
   obtain ⟨M,hMpos,hM⟩:=hbdd
   rw [Metric.continuousAt_iff]
   intro ε hε
   refine ⟨ε / (8*M),by positivity,fun w hw=>?_⟩
   have hce_v : QK D α v=0:=by dsimp only [QK];rw [dif_neg hv]
   rw [hce_v,dZR]
   by_cases hwgt : (1 / 8 : ℝ)< ‖w‖
   ·dsimp only [QK];rw [dif_pos hwgt,norm_smul,rNA]
    have hnorm_diff : ‖w‖ - 1 / 8< ε / (8*M):=by
     have h1 : ‖w‖ - ‖v‖≤ ‖w - v‖:=norm_sub_norm_le w v
     rw [heq18] at h1;rw [dist_eq_norm] at hw;linarith
    rw [abs_of_nonneg (le_min zero_le_one (by linarith))]
    calc
     min 1 (8*(‖w‖ - 1 / 8))*‖(D.i0 (QM α (Qo w (by linarith)))).1‖
      ≤ (8*(‖w‖ - 1 / 8))*M:=mul_le_mul (min_le_right _ _) (hM _) (norm_nonneg _) (by linarith)
     _< (8*(ε / (8*M)))*M:=mul_lt_mul_of_pos_right (by linarith) hMpos
     _=ε:=by field_simp [ne_of_gt hMpos]
   ·dsimp only [QK];rw [dif_neg hwgt,norm_zero];exact hε
def Ze (D : SuccData K n) (α : Qj K n) (v : Fin (n+1)→ ℝ) :
  Q0h D :=
 open Classical in
 (QK D α v,
 lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖),
 lp.single (E:=fun _ : Qj K n=>(Fin (n+1)→ ℝ)) ⊤ α ((1 - ‖v‖)•v))
lemma Q4b (D : SuccData K n) (α : Qj K n) (v : Fin (n+1)→ ℝ)
  (_hv : v∈mCB 0 1) : Ze D α v∈XC D:=by
 classical
 refine ⟨Or.inr ⟨α,0,by norm_num,fun β hne=>by
   change ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖) : _) : Qj K n→ ℝ) β≤ 0
   rw [QD,if_neg hne]⟩,?_,?_⟩
 ·by_cases h14 : (1 / 4 : ℝ)≤ ‖v‖
  ·left
   have h18 : (1 / 8 : ℝ)< ‖v‖:=by linarith
   have hmin : min 1 (8*(‖v‖ - 1 / 8))=1:=min_eq_left (by linarith)
   change QK D α v∈D.U
   dsimp only [QK];rw [dif_pos h18,hmin,one_smul]
   exact (D.i0 _).2
  ·right;refine ⟨α,?_⟩
   change (3 / 4 : ℝ)< ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖) : _) : Qj K n→ ℝ) α
   rw [QD,if_pos rfl];linarith
 ·intro β hβ1 hβ2
  change (1 / 8 : ℝ)≤ ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖) : _) : Qj K n→ ℝ) β at hβ1
  change ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖) : _) : Qj K n→ ℝ) β≤ 3 / 4 at hβ2
  rw [QD] at hβ1 hβ2
  by_cases hβα : β=α
  ·subst hβα
   rw [if_pos rfl] at hβ1 hβ2
   have h18 : (1 / 8 : ℝ)< ‖v‖:=by linarith
   have hmin : min 1 (8*(‖v‖ - 1 / 8))=1:=min_eq_left (by linarith)
   have hce : QK D β v=(D.i0 (QM β (Qo v (by linarith)))).1:=by
    dsimp only [QK];rw [dif_pos h18,hmin,one_smul]
   have hz_eval : ((Ze D β v).2.2 : Qj K n→ (Fin (n+1)→ ℝ)) β=(1 - ‖v‖)•v:=by
    change ((lp.single (E:=fun _ : Qj K n=>(Fin (n+1)→ ℝ)) ⊤ β ((1 - ‖v‖)•v) : _) : _) β=_
    rw [QD,if_pos rfl]
   have hzpos : 0< ‖((Ze D β v).2.2 : Qj K n→ (Fin (n+1)→ ℝ)) β‖:=by
    rw [hz_eval,norm_smul,rNA,abs_of_pos (by linarith)]
    exact mul_pos (by linarith) (by linarith)
   refine ⟨by change QK D β v∈D.U;rw [hce];exact (D.i0 _).2,hzpos,fun s=>?_⟩
   have huv_eq : Qo (((Ze D β v).2.2 : Qj K n→ (Fin (n+1)→ ℝ)) β) hzpos =
     Qo v (by linarith):=by
    have h1 : ∀ (w : Fin (n+1)→ ℝ) (hw : 0< ‖w‖),w=(1 - ‖v‖)•v →
      Qo w hw=Qo v (by linarith):=fun w hw heq=>by
     subst heq;exact ZD (1 - ‖v‖) (by linarith) v (by linarith)
    exact h1 _ hzpos hz_eval
   rw [huv_eq];change (1 - (s : ℝ))•_+(s : ℝ)•QK D β v∈D.U
   rw [hce,← add_smul]
   have h1 : (1 - (s : ℝ))+(s : ℝ)=1:=by ring
   rw [h1,one_smul];exact (D.i0 _).2
  ·rw [if_neg hβα] at hβ1;linarith
lemma Q4o (D : SuccData K n) (α : Qj K n) (v : Fin (n+1)→ ℝ)
  (hv : v∈mS (0 : Fin (n+1)→ ℝ) 1) :
  Ze D α v=((D.i0 (QM α ⟨v,hv⟩)).1,0,0):=by
 classical
 have hnv : ‖v‖=1:=by rwa [mSm,dZR] at hv
 have h18 : (1 / 8 : ℝ)< ‖v‖:=by linarith
 have hmin : min 1 (8*(‖v‖ - 1 / 8))=1:=min_eq_left (by linarith)
 have huv : Qo v (by linarith)=⟨v,hv⟩:=by
  apply sEx;change ‖v‖⁻¹•v=v;rw [hnv,inv_one,one_smul]
 apply Prod.ext
 ·change QK D α v=(D.i0 (QM α ⟨v,hv⟩)).1
  dsimp only [QK];rw [dif_pos h18,hmin,one_smul,huv]
 ·apply Prod.ext
  ·ext β
   change ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v‖) : _) : Qj K n→ ℝ) β=0
   rw [QD,hnv,sub_self];split_ifs <;> rfl
  ·ext β i
   change ((lp.single (E:=fun _ : Qj K n=>(Fin (n+1)→ ℝ)) ⊤ α ((1 - ‖v‖)•v) : _) : _) β i=0
   rw [QD,hnv,sub_self,zero_smul];split_ifs <;> rfl
omit [T2Space K] in
lemma ZV {n : ℕ} (α₁ α₂ : Qj K n)
  (v₁ v₂ : Fin (n+1)→ ℝ)
  (hv₁ : v₁∈mB (0 : Fin (n+1)→ ℝ) 1)
  (hv₂ : v₂∈mB (0 : Fin (n+1)→ ℝ) 1)
  (hmap : cwM K (n+1) α₁ v₁ =
      cwM K (n+1) α₂ v₂) :
  α₁=α₂∧v₁=v₂:=by
 have hα : α₁=α₂:=by
  by_contra hne
  have hdisj:=cwPD K
   (sUn ⟨n+1,α₁⟩) (sUn ⟨n+1,α₂⟩)
   (fun heq=>hne (eq_of_heq ((Sigma.mk.inj_iff (a₁:=n+1) (a₂:=n+1)).mp heq).2))
  exact sDL.mp hdisj ⟨v₁,hv₁,hmap⟩ ⟨v₂,hv₂,rfl⟩
 subst hα
 have hinj:=(cwM K (n+1) α₁).injOn
 rw [cwSE K (n+1) α₁] at hinj
 exact ⟨rfl,hinj hv₁ hv₂ hmap⟩
def XD (D : SuccData K n) (x : Qb K (n+1)) : Q0h D :=
 open Classical in
 if hx : x.1∈Qb K n then ((D.i0 ⟨x.1,hx⟩).1,0,0)
 else
  let h:=Qi n x hx
  Ze D h.choose h.choose_spec.choose
lemma Q4k (D : SuccData K n) (x : Qb K (n+1)) : XD D x∈XC D:=by
 classical
 dsimp only [XD]
 split_ifs with hx
 ·refine ⟨?_,Or.inl (D.i0 ⟨x.1,hx⟩).2,fun α hα _=>by
    change (1 / 8 : ℝ)≤ 0 at hα;linarith⟩
  by_cases hne : Nonempty (Qj K n)
  ·exact Or.inr ⟨hne.some,0,by norm_num,fun β _=>by change (0 : ℝ)≤ 0;exact le_rfl⟩
  ·exact Or.inl (not_nonempty_iff.mp hne)
 ·exact Q4b D _ _ (bSC (Qi n x hx).choose_spec.choose_spec.1)
lemma Q2h (D : SuccData K n) (x : Qb K n) :
  XD D (QZ x)=((D.i0 x).1,0,0):=by
 classical
 dsimp only [XD,QZ];rw [dif_pos x.2]
lemma ZQ (D : SuccData K n) (α : Qj K n)
  (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
  XD D (QP α v)=Ze D α v.1:=by
 classical
 by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
 ·have hnot : (QP α v).1∉Qb K n:=fun hmem =>
   sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
  dsimp only [XD];rw [dif_neg hnot]
  let h:=Qi n (QP α v) hnot
  obtain ⟨hα,hv⟩:=ZV h.choose α h.choose_spec.choose v.1
   h.choose_spec.choose_spec.1 hlt h.choose_spec.choose_spec.2
  have hpair : ∀ {α₁ α₂ : Qj K n} {v₁ v₂ : Fin (n+1)→ ℝ},α₁=α₂→ v₁=v₂ →
    Ze D α₁ v₁=Ze D α₂ v₂:=by
   rintro _ _ _ _ rfl rfl;rfl
  exact hpair hα hv
 ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
   rw [mSm]
   have h1 : dist v.1 0≤ 1:=mCm.mp v.2
   have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
   linarith
  have hmem : (QP α v).1∈Qb K n:=Xu n α v.1 hsph
  dsimp only [XD];rw [dif_pos hmem]
  exact (Q4o D α v.1 hsph).symm
def Q21 (D : SuccData K n) : C(Qb K (n+1),XC D):=by
 classical
 letI:=D.hNE;letI:=D.hSE
 refine ⟨fun x=>⟨XD D x,Q4k D x⟩,cMk ?_ _⟩
 refine ZU (n+1) (XD D) fun m hm j=>?_
 by_cases hle : m≤ n
 ·have heq : (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    XD D ⟨cwM K m j v.1,
     Q1 hm j ⟨v.1,v.2,rfl⟩⟩) =
    fun v=>((D.i0 ⟨cwM K m j v.1,
     Q1 hle j ⟨v.1,v.2,rfl⟩⟩).1,0,0) :=
   funext fun v=>Q2h D ⟨_,Q1 hle j ⟨v.1,v.2,rfl⟩⟩
  rw [heq]
  have hmap_cont : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    (⟨cwM K m j v.1,
     Q1 hle j ⟨v.1,v.2,rfl⟩⟩ : Qb K n)) :=
   cMk
    (cDR.mp (cwCO K m j)) _
  exact (cV.comp (D.i0.continuous.comp hmap_cont)).prodMk cK
 ·have hmeq : m=n+1:=by omega
  subst hmeq
  have heq : (fun v : mCB (0 : Fin (n+1)→ ℝ) 1=>XD D (QP j v)) =
    fun v=>Ze D j v.1:=funext fun v=>ZQ D j v
  have hci : Continuous (Ze D j) :=
   (Q2b D j).prodMk
    (((Zb (E:=fun _ : Qj K n=>ℝ) j).comp (cK.sub continuous_norm)).prodMk
     ((Zb (E:=fun _ : Qj K n=>(Fin (n+1)→ ℝ)) j).comp
      ((cK.sub continuous_norm).smul cI)))
  exact heq ▸ hci.comp cV
def QI (D : SuccData K n) (α : Qj K n) (p : XC D) :
  Qb K (n+1) :=
 open Classical in
 let t:=(p.1.2.1 : Qj K n→ ℝ) α
 if ht14 : t≤ 1 / 4 then
  if hpU : p.1.1∈D.U then QZ (D.r0 ⟨p.1.1,hpU⟩) else QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
 else if ht38 : t≤ 3 / 8 then
  if hc : p.1.1∈D.U∧0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖ then
   let u:=Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hc.2
   let s : uI:=Q0 (3 - 8*t)
   if hseg : (1 - (s : ℝ))•(D.i0 (QM α u)).1+(s : ℝ)•p.1.1∈D.U then
    QZ (D.r0 ⟨(1 - (s : ℝ))•(D.i0 (QM α u)).1+(s : ℝ)•p.1.1,hseg⟩)
   else QZ (D.r0 ⟨p.1.1,hc.1⟩)
  else QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
 else if ht12 : t≤ 1 / 2 then
  if hz : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖ then
   QZ (D.H0 (Q0 (8*t - 3),QM α (Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hz)))
  else QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
 else if ht34 : t≤ 3 / 4 then
  if hz : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖ then
   let u:=Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hz
   QP α ⟨(3 - 4*t)•u.1,by
    rw [mCm,dZR,norm_smul,rNA,
     ZB,mul_one,abs_of_nonneg (by linarith)];linarith⟩
  else QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
 else
  QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
def ZR (D : SuccData K n) (p : XC D) : Qb K (n+1) :=
 open Classical in
 if hex : ∃ α : Qj K n,(1 / 4 : ℝ)< (p.1.2.1 : Qj K n→ ℝ) α then
  QI D hex.choose p
 else
  have hpU : p.1.1∈D.U:=by
   rcases p.2.2.1 with hU' | ⟨α,hα⟩
   ·exact hU'
   ·exfalso;exact hex ⟨α,by linarith⟩
  QZ (D.r0 ⟨p.1.1,hpU⟩)
lemma Q0u (D : SuccData K n) (α : Qj K n) (p : XC D)
  (hdom : ∀ β : Qj K n,β≠α→ (p.1.2.1 : Qj K n→ ℝ) β< 1 / 8) :
  ZR D p=QI D α p:=by
 classical
 dsimp only [ZR]
 split_ifs with hex
 ·have hch : hex.choose=α:=by
   by_contra hne;linarith [hdom hex.choose hne,hex.choose_spec]
  rw [hch]
 ·have ht14 : (p.1.2.1 : Qj K n→ ℝ) α≤ 1 / 4:=by
   by_contra hgt;push Not at hgt;exact hex ⟨α,hgt⟩
  have hpU : p.1.1∈D.U:=by
   rcases p.2.2.1 with hU' | ⟨β,hβ⟩
   ·exact hU'
   ·exfalso;exact hex ⟨β,by linarith⟩
  dsimp only [QI]
  rw [dif_pos ht14,dif_pos hpU]
lemma Q2q (D : SuccData K n) : Continuous (ZR D):=by
 classical
 let ι:=Qj K n
 rw [continuous_iff_continuousAt]
 intro p₀
 rcases p₀.2.1 with hEmp | ⟨α₀,c,hc_lt,hc_bound⟩
 ·have hconst_eq : ZR D=fun p =>
    QZ (D.r0 ⟨p.1.1,p.2.2.1.resolve_right (fun ⟨α,_⟩=>hEmp.elim α)⟩):=by
   ext p
   have hnex : ¬ ∃ α : ι,(1 / 4 : ℝ)< (p.1.2.1 : ι→ ℝ) α:=fun ⟨α,_⟩=>hEmp.elim α
   dsimp only [ZR];rw [dif_neg hnex]
  rw [hconst_eq]
  exact (Xo.comp (D.r0.continuous.comp ((cF.comp cV).subtype_mk _))).continuousAt
 ·let δ : ℝ:=(1 / 8 - c) / 2
  have hδ : 0< δ:=by dsimp only [δ];linarith
  let N0 : Set (XC D):={ p | ‖p.1.2.1 - p₀.1.2.1‖< δ }
  have hN0_open : IsOpen N0 :=
   isOpen_lt (((cF.comp (cS.comp cV)).sub cK).norm) cK
  have hp₀N0 : p₀∈N0:=by change ‖p₀.1.2.1 - p₀.1.2.1‖< δ;rw [sub_self,norm_zero];exact hδ
  have hN0_eq : ∀ p∈N0,ZR D p=QI D α₀ p:=fun p hp =>
   Q0u D α₀ p fun β hne=>by
    have h1 : |(p.1.2.1 : ι→ ℝ) β - (p₀.1.2.1 : ι→ ℝ) β|≤ ‖p.1.2.1 - p₀.1.2.1‖ :=
     lp.norm_apply_le_norm (by simp : (⊤ : ENNReal)≠0) (p.1.2.1 - p₀.1.2.1) β
    have h2 : (p.1.2.1 : ι→ ℝ) β - (p₀.1.2.1 : ι→ ℝ) β< δ:=lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt h1 hp)
    dsimp only [δ] at h2;linarith [hc_bound β hne]
  let tFun : XC D→ ℝ:=fun p=>(p.1.2.1 : ι→ ℝ) α₀
  have ht_cont : Continuous tFun:=(Qu α₀).comp (cF.comp (cS.comp cV))
  have hrAt_cont : ContinuousAt (QI D α₀) p₀:=by
   by_cases hlt14 : tFun p₀< 1 / 4
   ·let M : Set (XC D):=N0∩{ p | tFun p< 1 / 4 }
    have hM_open : IsOpen M:=hN0_open.inter (isOpen_lt ht_cont cK)
    have hMU : ∀ p∈M,p.1.1∈D.U:=fun p ⟨hpN,hpt⟩=>by
     rcases p.2.2.1 with hU' | ⟨β,hβ⟩
     ·exact hU'
     ·by_cases hβα : β=α₀
      ·subst hβα;change tFun p< 1 / 4 at hpt;linarith
      ·have h1 : |(p.1.2.1 : ι→ ℝ) β - (p₀.1.2.1 : ι→ ℝ) β|≤ ‖p.1.2.1 - p₀.1.2.1‖ :=
        lp.norm_apply_le_norm (by simp : (⊤ : ENNReal)≠0) (p.1.2.1 - p₀.1.2.1) β
       have h2 : (p.1.2.1 : ι→ ℝ) β - (p₀.1.2.1 : ι→ ℝ) β< δ:=lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt h1 hpN)
       dsimp only [δ] at h2;linarith [hc_bound β hβα]
    have hcont_on : ContinuousOn (QI D α₀) M:=by
     rw [cDR]
     have hcont_m : Continuous (fun p : M=>QZ (D.r0 ⟨p.1.1.1,hMU p.1 p.2⟩)) :=
      Xo.comp (D.r0.continuous.comp
       ((cF.comp (cV.comp cV)).subtype_mk
        (fun p : M=>hMU p.1 p.2)))
     have heq : M.domRestrict (QI D α₀)=fun p : M=>QZ (D.r0 ⟨p.1.1.1,hMU p.1 p.2⟩):=by
      funext ⟨p,hp⟩
      have hle : (p.1.2.1 : ι→ ℝ) α₀≤ 1 / 4:=le_of_lt hp.2
      dsimp only [Set.domRestrict,QI];rw [dif_pos hle,dif_pos (hMU p hp)]
     exact heq ▸ hcont_m
    exact hcont_on.continuousAt (hM_open.mem_nhds ⟨hp₀N0,hlt14⟩)
   ·by_cases hgt34 : (3 / 4 : ℝ)< tFun p₀
    ·let M : Set (XC D):={ p | (3 / 4 : ℝ)< tFun p }
     have hM_open : IsOpen M:=isOpen_lt cK ht_cont
     have hval : ∀ p∈M,QI D α₀ p=QP α₀ ⟨0,Metric.mem_closedBall_self zero_le_one⟩:=fun p hp=>by
      have hgt : (3 / 4 : ℝ)< (p.1.2.1 : ι→ ℝ) α₀:=hp
      dsimp only [QI]
      rw [dif_neg (by linarith),dif_neg (by linarith),dif_neg (by linarith),dif_neg (by linarith)]
     exact (continuousAt_const (y:=QP α₀ ⟨0,Metric.mem_closedBall_self zero_le_one⟩)).congr
      (Filter.eventuallyEq_of_mem (hM_open.mem_nhds hgt34) fun p hp=>(hval p hp).symm)
    ·obtain ⟨hp₀U,hz₀,hseg₀⟩:=p₀.2.2.2 α₀ (by linarith) (by linarith)
     let M0 : Set (XC D) :=
      {p | (1 / 8 : ℝ)< tFun p∧p.1.1∈D.U∧0< ‖(p.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀‖ }
     have hM0_open : IsOpen M0 :=
      (isOpen_lt cK ht_cont).inter
       ((D.hU.preimage (cF.comp cV)).inter
        (isOpen_lt continuous_const (((Qu α₀).comp (cS.comp (cS.comp cV))).norm)))
     have hp₀M0 : p₀∈M0:=⟨by linarith,hp₀U,hz₀⟩
     have huvM0 : Continuous (fun p : M0=>Qo ((p.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.2.2.2):=by
      refine cMk ?_ _
      have hz_c : Continuous (fun p : M0=>(p.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) :=
       (Qu α₀).comp (cS.comp (cS.comp (cV.comp cV)))
      exact (hz_c.norm.inv₀ (fun p=>ne_of_gt p.2.2.2)).smul hz_c
     let M : Set M0:={ p | ∀ s : uI,
       (1 - (s : ℝ))•(D.i0 (QM α₀ (Qo ((p.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.2.2.2))).1 +
        (s : ℝ)•p.1.1.1∈D.U }
     have hM_open_M0 : IsOpen M:=Q20 D.hU
      (((cK.sub (cV.comp cS)).smul
       (cV.comp (D.i0.continuous.comp ((Xf α₀).comp (huvM0.comp cF))))).add
       ((cV.comp cS).smul
        (cF.comp (cV.comp (cV.comp cF)))))
     let MV : Set (XC D):=Subtype.val '' M
     have hMV_open : IsOpen MV:=hM0_open.isOpenMap_subtype_val _ hM_open_M0
     have hp₀MV : p₀∈MV:=⟨⟨p₀,hp₀M0⟩,hseg₀,rfl⟩
     let f1 : M→ Qb K (n+1):=fun p=>QZ (D.r0 ⟨p.1.1.1.1,p.1.2.2.1⟩)
     let f2 : M→ Qb K (n+1):=fun p =>
      let s:=Q0 (3 - 8*tFun p.1.1)
      QZ (D.r0 ⟨(1 - (s : ℝ))•(D.i0 (QM α₀ (Qo ((p.1.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.1.2.2.2))).1 +
       (s : ℝ)•p.1.1.1.1,p.2 s⟩)
     let f3 : M→ Qb K (n+1):=fun p =>
      QZ (D.H0 (Q0 (8*tFun p.1.1 - 3),QM α₀ (Qo ((p.1.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.1.2.2.2)))
     let f4 : M→ Qb K (n+1):=fun p =>
      let u:=Qo ((p.1.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.1.2.2.2
      QP α₀ ⟨(Q0 (3 - 4*tFun p.1.1) : ℝ)•u.1,by
       rw [mCm,dZR,norm_smul,rNA,
        ZB,mul_one,abs_of_nonneg (Q0 _).2.1]
       exact (Q0 _).2.2⟩
     have htM : Continuous (fun p : M=>tFun p.1.1) :=
      ht_cont.comp (cV.comp cV)
     have huM : Continuous (fun p : M=>Qo ((p.1.1.1.2.2 : ι→ (Fin (n+1)→ ℝ)) α₀) p.1.2.2.2) :=
      huvM0.comp cV
     have hf1 : Continuous f1 :=
      Xo.comp (D.r0.continuous.comp
       ((cF.comp (cV.comp (cV.comp cV))).subtype_mk _))
     have hf2 : Continuous f2:=by
      have hs_c : Continuous (fun p : M=>Q0 (3 - 8*tFun p.1.1)) :=
       Q3.comp (cK.sub (cK.mul htM))
      exact Xo.comp (D.r0.continuous.comp (cMk
       (((cK.sub (cV.comp hs_c)).smul
        (cV.comp (D.i0.continuous.comp ((Xf α₀).comp huM)))).add
        ((cV.comp hs_c).smul
         (cF.comp (cV.comp (cV.comp cV))))) _))
     have hf3 : Continuous f3 :=
      Xo.comp (D.H0.continuous.comp
       ((Q3.comp ((cK.mul htM).sub cK)).prodMk
        ((Xf α₀).comp huM)))
     have hf4 : Continuous f4 :=
      (Q0f α₀).comp (cMk
       ((cV.comp (Q3.comp (cK.sub (cK.mul htM)))).smul
        (cV.comp huM)) _)
     let g34 : M→ Qb K (n+1):=fun p=>if tFun p.1.1≤ 1 / 2 then f3 p else f4 p
     have hg34 : Continuous g34:=Continuous.if_le hf3 hf4 htM cK fun p hp=>by
      have h1 : Q0 (8*tFun p.1.1 - 3)=1:=Q2 (by linarith)
      have h2 : Q0 (3 - 4*tFun p.1.1)=1:=Q2 (by linarith)
      dsimp only [f3,f4];rw [h1,D.H0.apply_one]
      apply sEx
      change cwM K (n+1) α₀ (Qo _ _).1 =
       cwM K (n+1) α₀ ((Q0 (3 - 4*tFun p.1.1) : ℝ)•(Qo _ _).1)
      rw [h2]
      exact cA (cwM K (n+1) α₀) (one_smul ℝ _).symm
     let g234 : M→ Qb K (n+1):=fun p=>if tFun p.1.1≤ 3 / 8 then f2 p else g34 p
     have hg234 : Continuous g234:=Continuous.if_le hf2 hg34 htM cK fun p hp=>by
      have hle12 : tFun p.1.1≤ 1 / 2:=by linarith
      dsimp only [g34];rw [if_pos hle12]
      dsimp only [f2,f3]
      have h1 : Q0 (3 - 8*tFun p.1.1)=0:=Q4 (by linarith)
      have h2 : Q0 (8*tFun p.1.1 - 3)=0:=Q4 (by linarith)
      rw [h1,h2,D.H0.apply_zero]
      change QZ (D.r0 _)=QZ (D.r0 (D.i0 _))
      congr 1;apply cA D.r0;apply sEx
      change (1 - (0 : ℝ))•_+(0 : ℝ)•_=_;simp
     let g1234 : M→ Qb K (n+1):=fun p=>if tFun p.1.1≤ 1 / 4 then f1 p else g234 p
     have hg1234 : Continuous g1234:=Continuous.if_le hf1 hg234 htM cK fun p hp=>by
      have hle38 : tFun p.1.1≤ 3 / 8:=by linarith
      dsimp only [g234];rw [if_pos hle38]
      dsimp only [f1,f2]
      have h1 : Q0 (3 - 8*tFun p.1.1)=1:=Q2 (by linarith)
      rw [h1]
      congr 1;apply cA D.r0;apply sEx
      change _=(1 - (1 : ℝ))•_+(1 : ℝ)•_;simp
     have hg_eq : ∀ p : M,QI D α₀ p.1.1=g1234 p:=fun p=>by
      dsimp only [QI,g1234,g234,g34,f1,f2,f3,f4,tFun]
      by_cases h14 : (p.1.1.1.2.1 : ι→ ℝ) α₀≤ 1 / 4
      ·rw [dif_pos h14,if_pos h14,dif_pos p.1.2.2.1]
      ·rw [dif_neg h14,if_neg h14]
       by_cases h38 : (p.1.1.1.2.1 : ι→ ℝ) α₀≤ 3 / 8
       ·rw [dif_pos h38,if_pos h38,dif_pos ⟨p.1.2.2.1,p.1.2.2.2⟩,dif_pos (p.2 _)]
       ·rw [dif_neg h38,if_neg h38]
        by_cases h12 : (p.1.1.1.2.1 : ι→ ℝ) α₀≤ 1 / 2
        ·rw [dif_pos h12,if_pos h12,dif_pos p.1.2.2.2]
        ·rw [dif_neg h12,if_neg h12]
         by_cases h34 : (p.1.1.1.2.1 : ι→ ℝ) α₀≤ 3 / 4
         ·rw [dif_pos h34,dif_pos p.1.2.2.2]
          refine cA (QP α₀) (sEx ?_)
          change (3 - 4*(p.1.1.1.2.1 : ι→ ℝ) α₀)•_=(Q0 (3 - 4*(p.1.1.1.2.1 : ι→ ℝ) α₀) : ℝ)•_
          rw [Qd (by linarith) (by linarith)]
         ·rw [dif_neg h34]
          refine cA (QP α₀) (sEx ?_)
          have hcl : Q0 (3 - 4*(p.1.1.1.2.1 : ι→ ℝ) α₀)=0 :=
           Q4 (by linarith)
          change (0 : Fin (n+1)→ ℝ)=(Q0 (3 - 4*(p.1.1.1.2.1 : ι→ ℝ) α₀) : ℝ)•_
          rw [hcl];simp
     have hcont_MV : ContinuousOn (QI D α₀) MV:=by
      rw [cDR]
      have hM0_of_MV : ∀ q : MV,q.1∈M0:=fun q=>q.2.choose_spec.2 ▸ q.2.choose.2
      have hM_of_MV : ∀ q : MV,(⟨q.1,hM0_of_MV q⟩ : M0)∈M:=fun q=>by
       have h1 : (⟨q.1,hM0_of_MV q⟩ : M0)=q.2.choose:=sEx q.2.choose_spec.2.symm
       exact h1 ▸ q.2.choose_spec.1
      let eM : MV ≃ₜ M :=
       {toFun:=fun q=>⟨⟨q.1,hM0_of_MV q⟩,hM_of_MV q⟩
        invFun:=fun p=>⟨p.1.1,⟨p.1,p.2,rfl⟩⟩
        left_inv:=fun q=>sEx rfl
        right_inv:=fun p=>sEx (sEx rfl)
        continuous_toFun:=cMk (cMk cV hM0_of_MV) hM_of_MV
        continuous_invFun:=cMk (cV.comp cV) (fun p=>⟨p.1,p.2,rfl⟩) }
      have heq : MV.domRestrict (QI D α₀)=g1234 ∘ eM:=funext fun q=>hg_eq (eM q)
      exact heq ▸ hg1234.comp eM.continuous
     exact hcont_MV.continuousAt (hMV_open.mem_nhds hp₀MV)
  exact hrAt_cont.congr (Filter.eventuallyEq_of_mem (hN0_open.mem_nhds hp₀N0) fun p hp=>(hN0_eq p hp).symm)
def Q4t (D : SuccData K n) : C(XC D,Qb K (n+1)) :=
 ⟨ZR D,Q2q D⟩
lemma Q43 (D : SuccData K n) (x : Qb K n) :
  Q4t D (Q21 D (QZ x))=QZ (D.r0 (D.i0 x)):=by
 classical
 change ZR D ⟨XD D (QZ x),_⟩=_
 have hnex : ¬ ∃ α : Qj K n,(1 / 4 : ℝ)< ((XD D (QZ x)).2.1 : Qj K n→ ℝ) α:=by
  rintro ⟨α,hα⟩
  rw [Q2h D x] at hα
  change (1 / 4 : ℝ)< 0 at hα;linarith
 dsimp only [ZR];rw [dif_neg hnex]
 congr 1;apply cA D.r0;apply sEx
 change (XD D (QZ x)).1=(D.i0 x).1
 rw [Q2h D x]
lemma Q1g (D : SuccData K n) (α : Qj K n)
  (p : XC D) (v : mCB (0 : Fin (n+1)→ ℝ) 1)
  (ht_eq : (p.1.2.1 : Qj K n→ ℝ) α=1 - ‖v.1‖)
  (he_eq : p.1.1=QK D α v.1)
  (hz_eq : (p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α=(1 - ‖v.1‖)•v.1)
  (hv12 : ¬ ‖v.1‖≤ 1 / 2) (hv58 : ‖v.1‖≤ 5 / 8) :
  QI D α p =
   QZ (D.H0 (Q0 (5 - 8*‖v.1‖),QM α (Qo v.1 (by linarith)))):=by
 classical
 have h18 : (1 / 8 : ℝ)< ‖v.1‖:=by linarith
 have hmin : min 1 (8*(‖v.1‖ - 1 / 8))=1:=min_eq_left (by linarith)
 have hce : QK D α v.1=(D.i0 (QM α (Qo v.1 (by linarith)))).1:=by
  dsimp only [QK];rw [dif_pos h18,hmin,one_smul]
 have hzpos : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖:=by
  rw [hz_eq,norm_smul,rNA,abs_of_pos (by linarith)];exact mul_pos (by linarith) (by linarith)
 have huv : Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hzpos =
   Qo v.1 (by linarith):=by
  have h1 : ∀ (w : Fin (n+1)→ ℝ) (hw : 0< ‖w‖),w=(1 - ‖v.1‖)•v.1 →
    Qo w hw=Qo v.1 (by linarith):=fun w hw heq=>by
   subst heq;exact ZD (1 - ‖v.1‖) (by linarith) v.1 (by linarith)
  exact h1 _ hzpos hz_eq
 dsimp only [QI]
 rw [dif_neg (by rw [ht_eq];linarith)]
 by_cases hv58_lt : ‖v.1‖< 5 / 8
 ·rw [dif_neg (by rw [ht_eq];linarith),dif_pos (by rw [ht_eq];linarith),dif_pos hzpos,huv]
  congr 1;apply cA D.H0;refine Prod.ext ?_ rfl
  exact cA Q0 (by rw [ht_eq];ring)
 ·have hv58_eq : ‖v.1‖=5 / 8:=by linarith
  have hpU : p.1.1∈D.U:=by rw [he_eq,hce];exact (D.i0 _).2
  rw [dif_pos (by rw [ht_eq];linarith),dif_pos ⟨hpU,hzpos⟩]
  have hseg_eq : ∀ s : uI,
    (1 - (s : ℝ))•(D.i0 (QM α (Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hzpos))).1 +
     (s : ℝ)•p.1.1 =
    (D.i0 (QM α (Qo v.1 (by linarith)))).1:=fun s=>by
   rw [huv,he_eq,hce,← add_smul,sub_add_cancel,one_smul]
  rw [dif_pos (by rw [hseg_eq];exact (D.i0 _).2)]
  have hcl0 : Q0 (5 - 8*‖v.1‖)=0:=Q4 (by rw [hv58_eq];norm_num)
  rw [hcl0]
  trans QZ (D.r0 (D.i0 (QM α (Qo v.1 (by linarith)))))
  ·congr 1;apply cA D.r0;apply sEx;exact hseg_eq _
  ·exact (cA QZ (D.H0.apply_zero _)).symm
lemma Q1j (D : SuccData K n) (α : Qj K n)
  (p : XC D) (v : mCB (0 : Fin (n+1)→ ℝ) 1)
  (ht_eq : (p.1.2.1 : Qj K n→ ℝ) α=1 - ‖v.1‖)
  (he_eq : p.1.1=QK D α v.1)
  (hz_eq : (p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α=(1 - ‖v.1‖)•v.1)
  (hv58 : ¬ ‖v.1‖≤ 5 / 8) :
  QI D α p =
   QZ (D.r0 (D.i0 (QM α (Qo v.1 (by linarith))))):=by
 classical
 have h18 : (1 / 8 : ℝ)< ‖v.1‖:=by linarith
 have hmin : min 1 (8*(‖v.1‖ - 1 / 8))=1:=min_eq_left (by linarith)
 have hce : QK D α v.1=(D.i0 (QM α (Qo v.1 (by linarith)))).1:=by
  dsimp only [QK];rw [dif_pos h18,hmin,one_smul]
 dsimp only [QI]
 by_cases hv34 : ‖v.1‖< 3 / 4
 ·rw [dif_neg (by rw [ht_eq];linarith),dif_pos (by rw [ht_eq];linarith)]
  have hzpos : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖:=by
   rw [hz_eq,norm_smul,rNA,abs_of_pos (by linarith)];exact mul_pos (by linarith) (by linarith)
  have hpU : p.1.1∈D.U:=by rw [he_eq,hce];exact (D.i0 _).2
  rw [dif_pos ⟨hpU,hzpos⟩]
  have huv : Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hzpos =
    Qo v.1 (by linarith):=by
   have h1 : ∀ (w : Fin (n+1)→ ℝ) (hw : 0< ‖w‖),w=(1 - ‖v.1‖)•v.1 →
     Qo w hw=Qo v.1 (by linarith):=fun w hw heq=>by
    subst heq;exact ZD (1 - ‖v.1‖) (by linarith) v.1 (by linarith)
   exact h1 _ hzpos hz_eq
  have hseg_eq : ∀ s : uI,
    (1 - (s : ℝ))•(D.i0 (QM α (Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hzpos))).1 +
     (s : ℝ)•p.1.1 =
    (D.i0 (QM α (Qo v.1 (by linarith)))).1:=fun s=>by
   rw [huv,he_eq,hce,← add_smul,sub_add_cancel,one_smul]
  rw [dif_pos (by rw [hseg_eq];exact (D.i0 _).2)]
  congr 1;apply cA D.r0;apply sEx;exact hseg_eq _
 ·rw [dif_pos (by rw [ht_eq];linarith)]
  have hpU : p.1.1∈D.U:=by rw [he_eq,hce];exact (D.i0 _).2
  rw [dif_pos hpU]
  congr 1;apply cA D.r0;apply sEx;exact he_eq.trans hce
lemma Q2t (D : SuccData K n) (α : Qj K n)
  (p : XC D) (v : mCB (0 : Fin (n+1)→ ℝ) 1)
  (ht_eq : (p.1.2.1 : Qj K n→ ℝ) α=1 - ‖v.1‖)
  (he_eq : p.1.1=QK D α v.1)
  (hz_eq : (p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α=(1 - ‖v.1‖)•v.1) :
  QI D α p =
   if hv14 : ‖v.1‖≤ 1 / 4 then QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
   else if hv12 : ‖v.1‖≤ 1 / 2 then
    QP α ⟨(4*‖v.1‖ - 1)•(Qo v.1 (by linarith)).1,by
     rw [mCm,dZR,norm_smul,rNA,
      ZB,mul_one,abs_of_nonneg (by linarith)];linarith⟩
   else if hv58 : ‖v.1‖≤ 5 / 8 then
    QZ (D.H0 (Q0 (5 - 8*‖v.1‖),QM α (Qo v.1 (by linarith))))
   else
    QZ (D.r0 (D.i0 (QM α (Qo v.1 (by linarith))))):=by
 classical
 by_cases hv14 : ‖v.1‖≤ 1 / 4
 ·rw [dif_pos hv14];dsimp only [QI]
  rw [dif_neg (by rw [ht_eq];linarith),dif_neg (by rw [ht_eq];linarith),
   dif_neg (by rw [ht_eq];linarith)]
  by_cases hv14_lt : ‖v.1‖< 1 / 4
  ·rw [dif_neg (by rw [ht_eq];linarith)]
  ·have hv14_eq : ‖v.1‖=1 / 4:=by linarith
   rw [dif_pos (by rw [ht_eq];linarith)]
   have hzpos : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖:=by
    rw [hz_eq,norm_smul,rNA,abs_of_pos (by linarith)];exact mul_pos (by linarith) (by linarith)
   rw [dif_pos hzpos]
   refine cA (QP α) (sEx ?_)
   change (3 - 4*(p.1.2.1 : Qj K n→ ℝ) α)•_=0
   rw [ht_eq,hv14_eq]
   have h0 : (3 - 4*(1 - (1 / 4 : ℝ)) : ℝ)=0:=by norm_num
   rw [h0,zero_smul]
 ·rw [dif_neg hv14]
  by_cases hv12 : ‖v.1‖≤ 1 / 2
  ·rw [dif_pos hv12];dsimp only [QI]
   rw [dif_neg (by rw [ht_eq];linarith),dif_neg (by rw [ht_eq];linarith)]
   have hzpos : 0< ‖(p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α‖:=by
    rw [hz_eq,norm_smul,rNA,abs_of_pos (by linarith)];exact mul_pos (by linarith) (by linarith)
   have huv : Qo ((p.1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α) hzpos =
     Qo v.1 (by linarith):=by
    have h1 : ∀ (w : Fin (n+1)→ ℝ) (hw : 0< ‖w‖),w=(1 - ‖v.1‖)•v.1 →
      Qo w hw=Qo v.1 (by linarith):=fun w hw heq=>by
     subst heq;exact ZD (1 - ‖v.1‖) (by linarith) v.1 (by linarith)
    exact h1 _ hzpos hz_eq
   by_cases hv12_lt : ‖v.1‖< 1 / 2
   ·rw [dif_neg (by rw [ht_eq];linarith),dif_pos (by rw [ht_eq];linarith),dif_pos hzpos]
    refine cA (QP α) (sEx ?_)
    change (3 - 4*(p.1.2.1 : Qj K n→ ℝ) α)•_=(4*‖v.1‖ - 1)•_
    rw [ht_eq,huv];congr 1;ring
   ·have hv12_eq : ‖v.1‖=1 / 2:=by linarith
    rw [dif_pos (by rw [ht_eq];linarith),dif_pos hzpos,huv]
    have hcl : Q0 (8*(p.1.2.1 : Qj K n→ ℝ) α - 3)=1 :=
     Q2 (by rw [ht_eq,hv12_eq];norm_num)
    rw [hcl,D.H0.apply_one]
    apply sEx
    change cwM K (n+1) α (Qo v.1 (by linarith)).1 =
     cwM K (n+1) α ((4*‖v.1‖ - 1)•(Qo v.1 (by linarith)).1)
    refine cA (cwM K (n+1) α) ?_
    have h1 : (4*‖v.1‖ - 1 : ℝ)=1:=by linarith
    rw [h1,one_smul]
  ·rw [dif_neg hv12]
   by_cases hv58 : ‖v.1‖≤ 5 / 8
   ·rw [dif_pos hv58]
    exact Q1g D α p v ht_eq he_eq hz_eq hv12 hv58
   ·rw [dif_neg hv58]
    exact Q1j D α p v ht_eq he_eq hz_eq hv58
lemma Q3w (D : SuccData K n) (α : Qj K n)
  (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
  Q4t D (Q21 D (QP α v)) =
   if hv14 : ‖v.1‖≤ 1 / 4 then QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
   else if hv12 : ‖v.1‖≤ 1 / 2 then
    QP α ⟨(4*‖v.1‖ - 1)•(Qo v.1 (by linarith)).1,by
     rw [mCm,dZR,norm_smul,rNA,
      ZB,mul_one,abs_of_nonneg (by linarith)];linarith⟩
   else if hv58 : ‖v.1‖≤ 5 / 8 then
    QZ (D.H0 (Q0 (5 - 8*‖v.1‖),QM α (Qo v.1 (by linarith))))
   else
    QZ (D.r0 (D.i0 (QM α (Qo v.1 (by linarith))))):=by
 classical
 have hdom : ∀ β : Qj K n,β≠α→ ((Q21 D (QP α v)).1.2.1 : Qj K n→ ℝ) β< 1 / 8:=by
  intro β hne
  change ((XD D (QP α v)).2.1 : Qj K n→ ℝ) β< 1 / 8
  rw [ZQ D α v]
  change ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v.1‖) : _) : Qj K n→ ℝ) β< 1 / 8
  rw [QD,if_neg hne];norm_num
 change ZR D (Q21 D (QP α v))=_
 rw [Q0u D α (Q21 D (QP α v)) hdom]
 have ht_eq : ((Q21 D (QP α v)).1.2.1 : Qj K n→ ℝ) α=1 - ‖v.1‖:=by
  change ((XD D (QP α v)).2.1 : Qj K n→ ℝ) α=1 - ‖v.1‖
  rw [ZQ D α v]
  change ((lp.single (E:=fun _ : Qj K n=>ℝ) ⊤ α (1 - ‖v.1‖) : _) : Qj K n→ ℝ) α=1 - ‖v.1‖
  rw [QD,if_pos rfl]
 have he_eq : (Q21 D (QP α v)).1.1=QK D α v.1:=by
  change (XD D (QP α v)).1=QK D α v.1
  rw [ZQ D α v];rfl
 have hz_eq : ((Q21 D (QP α v)).1.2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α=(1 - ‖v.1‖)•v.1:=by
  change ((XD D (QP α v)).2.2 : Qj K n→ (Fin (n+1)→ ℝ)) α=(1 - ‖v.1‖)•v.1
  rw [ZQ D α v]
  change ((lp.single (E:=fun _ : Qj K n=>(Fin (n+1)→ ℝ)) ⊤ α ((1 - ‖v.1‖)•v.1) : _) : _) α=_
  rw [QD,if_pos rfl]
 exact Q2t D α (Q21 D (QP α v)) v ht_eq he_eq hz_eq
def X8 (D : SuccData K n) (α : Qj K n)
  (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) : Qb K (n+1) :=
 if hv14 : ‖v.1‖≤ 1 / 4 then QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩
 else if hv12 : ‖v.1‖≤ 1 / 2 then
  QP α ⟨(4*‖v.1‖ - 1)•(Qo v.1 (by linarith)).1,by
   rw [mCm,dZR,norm_smul,rNA,
    ZB,mul_one,abs_of_nonneg (by linarith)];linarith⟩
 else if hv58 : ‖v.1‖≤ 5 / 8 then
  QZ (D.H0 (Q0 ((s : ℝ)+(1 - (s : ℝ))*(5 - 8*‖v.1‖)),QM α (Qo v.1 (by linarith))))
 else
  QZ (D.H0 (s,QM α (Qo v.1 (by linarith))))
lemma Q23 (D : SuccData K n) (α : Qj K n) :
  Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>X8 D α p.2 p.1):=by
 have hnorm : Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>‖p.1.1‖) :=
  (cV.comp cF).norm
 let S1 : Set (mCB (0 : Fin (n+1)→ ℝ) 1×uI):={ p | ‖p.1.1‖≤ 1 / 4 }
 let S2 : Set (mCB (0 : Fin (n+1)→ ℝ) 1×uI):={ p | 1 / 4≤ ‖p.1.1‖ }
 have hS1 : IsClosed S1:=isClosed_le hnorm cK
 have hS2 : IsClosed S2:=isClosed_le cK hnorm
 rw [continuous_iff_isClosed]
 intro C hC
 have hsplit : (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>X8 D α p.2 p.1) ⁻¹' C =
   ((fun p=>X8 D α p.2 p.1) ⁻¹' C∩S1)∪((fun p=>X8 D α p.2 p.1) ⁻¹' C∩S2):=by
  ext p;simp only [Set.mem_union,sIn,sPe]
  exact ⟨fun hp=>(le_total ‖p.1.1‖ (1 / 4)).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
   fun h=>h.elim And.left And.left⟩
 rw [hsplit]
 refine IsClosed.union ?_ ?_
 ·have hc1 : Continuous (fun p : S1=>X8 D α p.1.2 p.1.1):=by
   have heq : (fun p : S1=>X8 D α p.1.2 p.1.1) =
     fun _=>QP α ⟨0,Metric.mem_closedBall_self zero_le_one⟩:=by
    funext ⟨⟨v,s⟩,hv⟩
    have hv' : ‖v.1‖≤ 1 / 4:=hv
    dsimp only [X8];rw [dif_pos hv']
   exact heq ▸ cK
  have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm,Subtype.exists]
  exact ⟨fun ⟨hpC,hpS⟩=>⟨p,hpS,hpC,rfl⟩,fun ⟨q,hqS,hqC,hqp⟩=>hqp ▸ ⟨hqC,hqS⟩⟩
 ·have huvS2 : Continuous (fun p : S2=>Qo p.1.1.1 (by have:=p.2;change (1 / 4 : ℝ)≤ ‖p.1.1.1‖ at this;linarith)):=by
   refine cMk ?_ _
   have hv_c : Continuous (fun p : S2=>p.1.1.1) :=
    cV.comp (cF.comp cV)
   exact (hv_c.norm.inv₀ (fun p=>by have:=p.2;change (1 / 4 : ℝ)≤ ‖p.1.1.1‖ at this;linarith)).smul hv_c
  have hnormS2 : Continuous (fun p : S2=>‖p.1.1.1‖):=hnorm.comp cV
  let gA1 : S2→ Qb K (n+1):=fun p =>
   QP α ⟨(Q0 (4*‖p.1.1.1‖ - 1) : ℝ)•(Qo p.1.1.1 (by have:=p.2;change (1 / 4 : ℝ)≤ ‖p.1.1.1‖ at this;linarith)).1,by
    rw [mCm,dZR,norm_smul,rNA,
     ZB,mul_one,abs_of_nonneg (Q0 _).2.1]
    exact (Q0 _).2.2⟩
  let gA2 : S2→ Qb K (n+1):=fun p =>
   QZ (D.H0 (Q0 ((p.1.2 : ℝ)+(1 - (p.1.2 : ℝ))*(5 - 8*‖p.1.1.1‖)),
    QM α (Qo p.1.1.1 (by have:=p.2;change (1 / 4 : ℝ)≤ ‖p.1.1.1‖ at this;linarith))))
  let gA3 : S2→ Qb K (n+1):=fun p =>
   QZ (D.H0 (p.1.2,QM α (Qo p.1.1.1 (by have:=p.2;change (1 / 4 : ℝ)≤ ‖p.1.1.1‖ at this;linarith))))
  have hgA1 : Continuous gA1:=(Q0f α).comp (cMk
   ((cV.comp (Q3.comp ((cK.mul hnormS2).sub cK))).smul
    (cV.comp huvS2)) _)
  have hgA2 : Continuous gA2:=Xo.comp (D.H0.continuous.comp
   ((Q3.comp
    ((cV.comp (cS.comp cV)).add
     ((cK.sub (cV.comp (cS.comp cV))).mul
      (cK.sub (cK.mul hnormS2))))).prodMk
    ((Xf α).comp huvS2)))
  have hgA3 : Continuous gA3:=Xo.comp (D.H0.continuous.comp
   ((cS.comp cV).prodMk ((Xf α).comp huvS2)))
  let g23 : S2→ Qb K (n+1):=fun p=>if ‖p.1.1.1‖≤ 5 / 8 then gA2 p else gA3 p
  have hg23 : Continuous g23:=Continuous.if_le hgA2 hgA3 hnormS2 cK fun p hp=>by
   dsimp only [gA2,gA3]
   have hcl : Q0 ((p.1.2 : ℝ)+(1 - (p.1.2 : ℝ))*(5 - 8*‖p.1.1.1‖))=p.1.2:=by
    apply sEx
    have : 5 - 8*‖p.1.1.1‖=0:=by linarith
    rw [this,mul_zero,add_zero,Qd p.1.2.2.1 p.1.2.2.2]
   rw [hcl]
  let g123 : S2→ Qb K (n+1):=fun p=>if ‖p.1.1.1‖≤ 1 / 2 then gA1 p else g23 p
  have hg123 : Continuous g123:=Continuous.if_le hgA1 hg23 hnormS2 cK fun p hp=>by
   have h58 : ‖p.1.1.1‖≤ 5 / 8:=by linarith
   dsimp only [g23];rw [if_pos h58]
   dsimp only [gA1,gA2]
   have hcl1 : Q0 (4*‖p.1.1.1‖ - 1)=1:=Q2 (by linarith)
   have hcl2 : Q0 ((p.1.2 : ℝ)+(1 - (p.1.2 : ℝ))*(5 - 8*‖p.1.1.1‖))=1:=by
    apply Q2;have : 5 - 8*‖p.1.1.1‖=1:=by linarith
    rw [this];linarith
   rw [hcl2,D.H0.apply_one]
   apply sEx
   change cwM K (n+1) α ((Q0 (4*‖p.1.1.1‖ - 1) : ℝ)•(Qo p.1.1.1 _).1) =
    cwM K (n+1) α (Qo p.1.1.1 _).1
   rw [hcl1]
   exact cA (cwM K (n+1) α) (one_smul ℝ _)
  have hc2 : Continuous (fun p : S2=>X8 D α p.1.2 p.1.1):=by
   have heq : (fun p : S2=>X8 D α p.1.2 p.1.1)=g123:=by
    funext p
    have hge14 : (1 / 4 : ℝ)≤ ‖p.1.1.1‖:=p.2
    dsimp only [X8,g123]
    by_cases h14 : ‖p.1.1.1‖≤ 1 / 4
    ·rw [dif_pos h14,if_pos (by linarith)]
     dsimp only [gA1]
     refine cA (QP α) (sEx ?_)
     have h0 : Q0 (4*‖p.1.1.1‖ - 1)=0:=Q4 (by linarith)
     change (0 : Fin (n+1)→ ℝ)=(Q0 (4*‖p.1.1.1‖ - 1) : ℝ)•_
     rw [h0];simp
    ·rw [dif_neg h14]
     by_cases h12 : ‖p.1.1.1‖≤ 1 / 2
     ·rw [dif_pos h12,if_pos h12]
      dsimp only [gA1]
      refine cA (QP α) (sEx ?_)
      change (4*‖p.1.1.1‖ - 1)•_=(Q0 (4*‖p.1.1.1‖ - 1) : ℝ)•_
      rw [Qd (by linarith) (by linarith)]
     ·rw [dif_neg h12,if_neg h12]
      dsimp only [g23]
      by_cases h58 : ‖p.1.1.1‖≤ 5 / 8
      ·rw [dif_pos h58,if_pos h58]
      ·rw [dif_neg h58,if_neg h58]
   exact heq ▸ hg123
  have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm,Subtype.exists]
  exact ⟨fun ⟨hpC,hpS⟩=>⟨p,hpS,hpC,rfl⟩,fun ⟨q,hqS,hqC,hqp⟩=>hqp ▸ ⟨hqC,hqS⟩⟩
def Z8 (α : Qj K n)
  (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) : Qb K (n+1) :=
 let lam : ℝ:=(1 - (s : ℝ))*(if ‖v.1‖=0 then 0 else (Q0 (4*‖v.1‖ - 1) : ℝ) / ‖v.1‖)+(s : ℝ)
 QP α ⟨lam•v.1,by
  rw [mCm,dZR,norm_smul,rNA]
  have hnv1 : ‖v.1‖≤ 1:=by
   have h:=mCm.mp v.2;rwa [dZR] at h
  by_cases h0 : ‖v.1‖=0
  ·rw [h0,mul_zero];exact zero_le_one
  ·have hpos : 0< ‖v.1‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   dsimp only [lam];rw [if_neg h0]
   have hnonneg : 0≤ (1 - (s : ℝ))*((Q0 (4*‖v.1‖ - 1) : ℝ) / ‖v.1‖)+(s : ℝ) :=
    add_nonneg (mul_nonneg (by linarith [s.2.2]) (div_nonneg (Q0 _).2.1 (le_of_lt hpos))) s.2.1
   rw [abs_of_nonneg hnonneg,add_mul,mul_assoc,div_mul_cancel₀ _ h0]
   have hcl1 : (Q0 (4*‖v.1‖ - 1) : ℝ)≤ 1:=(Q0 _).2.2
   nlinarith [s.2.1,s.2.2]⟩
omit [T2Space K] in
lemma Q25 (α : Qj K n) :
  Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI =>
   Z8 (K:=K) (n:=n) α p.2 p.1):=by
 refine (Q0f α).comp (cMk ?_ _)
 have hcoeff : Continuous (fun v : mCB (0 : Fin (n+1)→ ℝ) 1 =>
   if ‖v.1‖=0 then (0 : ℝ) else (Q0 (4*‖v.1‖ - 1) : ℝ) / ‖v.1‖):=by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hlt : ‖v.1‖< 1 / 4
  ·let N : Set (mCB (0 : Fin (n+1)→ ℝ) 1):={ w | ‖w.1‖< 1 / 4 }
   have hN_open : IsOpen N:=isOpen_lt cV.norm cK
   refine (continuousAt_const (y:=(0 : ℝ))).congr (Filter.eventuallyEq_of_mem (hN_open.mem_nhds hlt) fun w hw=>?_)
   change ‖w.1‖< 1 / 4 at hw
   by_cases h0 : ‖w.1‖=0
   ·rw [if_pos h0]
   ·have hcl : Q0 (4*‖w.1‖ - 1)=0:=Q4 (by linarith)
    rw [if_neg h0,hcl];simp
  ·let N : Set (mCB (0 : Fin (n+1)→ ℝ) 1):={ w | (1 / 8 : ℝ)< ‖w.1‖ }
   have hN_open : IsOpen N:=isOpen_lt cK cV.norm
   have hvN : v∈N:=by change (1 / 8 : ℝ)< ‖v.1‖;linarith
   have hcN : Continuous (fun w : N=>(Q0 (4*‖w.1.1‖ - 1) : ℝ) / ‖w.1.1‖) :=
    (cV.comp (Q3.comp
     ((cK.mul (cV.comp cV).norm).sub cK))).div
     (cV.comp cV).norm
     (fun w=>by have:=w.2;change (1 / 8 : ℝ)< ‖w.1.1‖ at this;linarith)
   have hcont_on : ContinuousOn (fun w : mCB (0 : Fin (n+1)→ ℝ) 1 =>
     if ‖w.1‖=0 then (0 : ℝ) else (Q0 (4*‖w.1‖ - 1) : ℝ) / ‖w.1‖) N:=by
    rw [cDR]
    convert hcN using 1
    ext ⟨w,hw⟩
    have hne : ‖w.1‖≠0:=by change (1 / 8 : ℝ)< ‖w.1‖ at hw;linarith
    dsimp only [Set.domRestrict];rw [if_neg hne]
   exact hcont_on.continuousAt (hN_open.mem_nhds hvN)
 exact (((cK.sub (cV.comp cS)).mul (hcoeff.comp cF)).add
  (cV.comp cS)).smul (cV.comp cF)
lemma Q4f (D : SuccData K n) :
  Nonempty (cH ((Q4t D).comp (Q21 D)) (cId (Qb K (n+1)))):=by
 classical
 let HAFun (p : uI×Qb K (n+1)) : Qb K (n+1) :=
  if hx : p.2.1∈Qb K n then QZ (D.H0 (p.1,⟨p.2.1,hx⟩))
  else
   let h:=Qi n p.2 hx
   X8 D h.choose p.1 ⟨h.choose_spec.choose,bSC h.choose_spec.choose_spec.1⟩
 have hHA_sk (s : uI) (x : Qb K n) : HAFun (s,QZ x)=QZ (D.H0 (s,x)):=by
  dsimp only [HAFun,QZ];rw [dif_pos x.2]
 have hHA_cell (α : Qj K n) (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
   HAFun (s,QP α v)=X8 D α s v:=by
  by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
  ·have hnot : (QP α v).1∉Qb K n:=fun hmem =>
    sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
   dsimp only [HAFun];rw [dif_neg hnot]
   let h:=Qi n (QP α v) hnot
   obtain ⟨hα,hv⟩:=ZV h.choose α h.choose_spec.choose v.1
    h.choose_spec.choose_spec.1 hlt h.choose_spec.choose_spec.2
   have hpair : ∀ {α₁ α₂ : Qj K n} {v₁ v₂ : mCB (0 : Fin (n+1)→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ X8 D α₁ s v₁=X8 D α₂ s v₂:=by
    rintro _ _ _ _ rfl rfl;rfl
   exact hpair hα (sEx hv)
  ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
    linarith
   have hmem : (QP α v).1∈Qb K n:=Xu n α v.1 hsph
   have hnv : ‖v.1‖=1:=by rwa [mSm,dZR] at hsph
   have huv : Qo v.1 (by linarith)=⟨v.1,hsph⟩:=by
    apply sEx;change ‖v.1‖⁻¹•v.1=v.1;rw [hnv,inv_one,one_smul]
   dsimp only [HAFun,X8]
   rw [dif_pos hmem,dif_neg (by linarith),dif_neg (by linarith),dif_neg (by linarith),huv]
   rfl
 have hHA_cont : Continuous HAFun:=by
  refine Xl (n+1) HAFun fun m hm j=>?_
  by_cases hle : m≤ n
  ·have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HAFun (p.2,⟨cwM K m j p.1.1,
      Q1 hm j ⟨p.1.1,p.1.2,rfl⟩⟩)) =
     fun p=>QZ (D.H0 (p.2,⟨cwM K m j p.1.1,
      Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩)) :=
    funext fun p=>hHA_sk p.2 ⟨_,Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩
   rw [heq]
   have hmap_c : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
     (⟨cwM K m j v.1,
      Q1 hle j ⟨v.1,v.2,rfl⟩⟩ : Qb K n)) :=
    cMk
     (cDR.mp (cwCO K m j)) _
   exact Xo.comp (D.H0.continuous.comp (cS.prodMk (hmap_c.comp cF)))
  ·have hmeq : m=n+1:=by omega
   subst hmeq
   have heq : (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI =>
     HAFun (p.2,QP j p.1))=fun p=>X8 D j p.2 p.1 :=
    funext fun p=>hHA_cell j p.2 p.1
   exact heq ▸ Q23 D j
 let midMap : C(Qb K (n+1),Qb K (n+1)) :=
  ⟨fun x=>HAFun (1,x),hHA_cont.comp (cK.prodMk cI)⟩
 let HA : cH ((Q4t D).comp (Q21 D)) midMap:={
  toFun:=HAFun
  continuous_toFun:=hHA_cont
  map_zero_left x:=by
   by_cases hx : x.1∈Qb K n
   ·have hx' : QZ ⟨x.1,hx⟩=x:=sEx rfl
    rw [← hx',hHA_sk,ContinuousMap.comp_apply,Q43,D.H0.apply_zero];rfl
   ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
    have hxv' : QP α ⟨v,bSC hv⟩=x:=sEx hxv
    rw [← hxv',hHA_cell,ContinuousMap.comp_apply,Q3w]
    dsimp only [X8]
    by_cases h14 : ‖v‖≤ 1 / 4
    ·rw [dif_pos h14,dif_pos h14]
    ·rw [dif_neg h14,dif_neg h14]
     by_cases h12 : ‖v‖≤ 1 / 2
     ·rw [dif_pos h12,dif_pos h12]
     ·rw [dif_neg h12,dif_neg h12]
      by_cases h58 : ‖v‖≤ 5 / 8
      ·rw [dif_pos h58,dif_pos h58]
       congr 1;apply cA D.H0;refine Prod.ext (sEx ?_) rfl
       change (Q0 (0+(1 - 0)*(5 - 8*‖v‖)) : ℝ)=(Q0 (5 - 8*‖v‖) : ℝ)
       rw [sub_zero,zero_add,one_mul]
      ·rw [dif_neg h58,dif_neg h58,D.H0.apply_zero];rfl
  map_one_left _:=rfl
 }
 let HBFun (p : uI×Qb K (n+1)) : Qb K (n+1) :=
  if hx : p.2.1∈Qb K n then p.2
  else
   let h:=Qi n p.2 hx
   Z8 h.choose p.1 ⟨h.choose_spec.choose,bSC h.choose_spec.choose_spec.1⟩
 have hHB_cell (α : Qj K n) (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
   HBFun (s,QP α v)=Z8 α s v:=by
  by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
  ·have hnot : (QP α v).1∉Qb K n:=fun hmem =>
    sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
   dsimp only [HBFun];rw [dif_neg hnot]
   let h:=Qi n (QP α v) hnot
   obtain ⟨hα,hv⟩:=ZV h.choose α h.choose_spec.choose v.1
    h.choose_spec.choose_spec.1 hlt h.choose_spec.choose_spec.2
   have hpair : ∀ {α₁ α₂ : Qj K n} {v₁ v₂ : mCB (0 : Fin (n+1)→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ Z8 α₁ s v₁=Z8 α₂ s v₂:=by
    rintro _ _ _ _ rfl rfl;rfl
   exact hpair hα (sEx hv)
  ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
    linarith
   have hmem : (QP α v).1∈Qb K n:=Xu n α v.1 hsph
   have hnv : ‖v.1‖=1:=by rwa [mSm,dZR] at hsph
   have hne0 : ‖v.1‖≠0:=by linarith
   have hcl : Q0 (4*‖v.1‖ - 1)=1:=Q2 (by linarith)
   dsimp only [HBFun,Z8];rw [dif_pos hmem]
   refine cA (QP α) (sEx ?_)
   change v.1=((1 - (s : ℝ))*(if ‖v.1‖=0 then 0 else (Q0 (4*‖v.1‖ - 1) : ℝ) / ‖v.1‖)+(s : ℝ))•v.1
   rw [if_neg hne0,hcl,hnv]
   have : (1 - (s : ℝ))*(((1 : uI) : ℝ) / 1)+(s : ℝ)=1:=by simp
   rw [this,one_smul]
 have hHB_cont : Continuous HBFun:=by
  refine Xl (n+1) HBFun fun m hm j=>?_
  by_cases hle : m≤ n
  ·have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HBFun (p.2,⟨cwM K m j p.1.1,
      Q1 hm j ⟨p.1.1,p.1.2,rfl⟩⟩)) =
     fun p=>⟨cwM K m j p.1.1,
      Q1 hm j ⟨p.1.1,p.1.2,rfl⟩⟩:=funext fun p=>by
    have hmem : cwM K m j p.1.1∈Qb K n :=
     Q1 hle j ⟨p.1.1,p.1.2,rfl⟩
    dsimp only [HBFun];rw [dif_pos hmem]
   rw [heq]
   exact cMk
    ((cDR.mp (cwCO K m j)).comp cF) _
  ·have hmeq : m=n+1:=by omega
   subst hmeq
   have heq : (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI =>
     HBFun (p.2,QP j p.1))=fun p=>Z8 j p.2 p.1 :=
    funext fun p=>hHB_cell j p.2 p.1
   exact heq ▸ Q25 j
 let HB : cH midMap (cId (Qb K (n+1))):={
  toFun:=HBFun
  continuous_toFun:=hHB_cont
  map_zero_left x:=by
   by_cases hx : x.1∈Qb K n
   ·change HBFun (0,x)=HAFun (1,x)
    dsimp only [HBFun,HAFun];rw [dif_pos hx,dif_pos hx,D.H0.apply_one];rfl
   ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
    have hxv' : QP α ⟨v,bSC hv⟩=x:=sEx hxv
    rw [← hxv',hHB_cell]
    change Z8 α 0 ⟨v,_⟩=HAFun (1,QP α ⟨v,_⟩)
    rw [hHA_cell]
    dsimp only [Z8,X8]
    by_cases h14 : ‖v‖≤ 1 / 4
    ·rw [dif_pos h14]
     refine cA (QP α) (sEx ?_)
     change ((1 - (0 : ℝ))*(if ‖v‖=0 then 0 else (Q0 (4*‖v‖ - 1) : ℝ) / ‖v‖)+0)•v=0
     by_cases h0 : ‖v‖=0
     ·rw [if_pos h0];simp
     ·have hcl : Q0 (4*‖v‖ - 1)=0:=Q4 (by linarith)
      rw [if_neg h0,hcl];simp
    ·have hne0 : ‖v‖≠0:=by linarith
     rw [dif_neg h14]
     by_cases h12 : ‖v‖≤ 1 / 2
     ·rw [dif_pos h12]
      refine cA (QP α) (sEx ?_)
      change ((1 - (0 : ℝ))*(if ‖v‖=0 then 0 else (Q0 (4*‖v‖ - 1) : ℝ) / ‖v‖)+0)•v =
       (4*‖v‖ - 1)•(‖v‖⁻¹•v)
      have hcl : (Q0 (4*‖v‖ - 1) : ℝ)=4*‖v‖ - 1:=Qd (by linarith) (by linarith)
      rw [if_neg hne0,hcl,sub_zero,one_mul,add_zero,smul_smul,div_eq_mul_inv]
     ·rw [dif_neg h12]
      have hcl : Q0 (4*‖v‖ - 1)=1:=Q2 (by linarith)
      have h1eq : (((1 - ((0 : uI) : ℝ))*(if ‖v‖=0 then 0 else (Q0 (4*‖v‖ - 1) : ℝ) / ‖v‖)+((0 : uI) : ℝ))•v) =
        (Qo v (by linarith)).1:=by
       rw [if_neg hne0,hcl];change ((1 - (0 : ℝ))*((1 : ℝ) / ‖v‖)+0)•v=‖v‖⁻¹•v
       simp [one_div]
      by_cases h58 : ‖v‖≤ 5 / 8
      ·rw [dif_pos h58]
       have hcl1 : Q0 (((1 : uI) : ℝ)+(1 - ((1 : uI) : ℝ))*(5 - 8*‖v‖))=1 :=
        Q2 (by change (1 : ℝ)≤ 1+(1 - 1)*(5 - 8*‖v‖);linarith)
       rw [hcl1,D.H0.apply_one]
       apply sEx
       exact cA (cwM K (n+1) α) h1eq
      ·rw [dif_neg h58,D.H0.apply_one]
       apply sEx
       exact cA (cwM K (n+1) α) h1eq
  map_one_left x:=by
   by_cases hx : x.1∈Qb K n
   ·dsimp only [HBFun];rw [dif_pos hx];rfl
   ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
    have hxv' : QP α ⟨v,bSC hv⟩=x:=sEx hxv
    rw [← hxv',hHB_cell]
    dsimp only [Z8]
    congr 1;apply sEx
    change ((1 - (1 : ℝ))*_+1)•v=v;simp
 }
 exact ⟨HA.trans HB⟩
theorem Q2v (n : ℕ) (hprev : XH (Qb K n)) :
  XH (Qb K (n+1)):=by
 rcases hprev with ⟨E,hNE,hSE,U,hU,i0,r0,⟨H0⟩⟩
 let D : SuccData K n:=⟨E,hNE,hSE,U,hU,i0,r0,H0⟩
 exact ⟨Q0h D,inferInstance,inferInstance,XC D,Q41 D,
  Q21 D,Q4t D,Q4f D⟩
theorem Q48 (n : ℕ) : XH (Qb K n):=by
 induction n with
 | zero=>exact Q2y
 | succ n ih=>exact Q2v n ih
end
section
inductive SeqTelRel {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1))) :
  (Σ n : ℕ,X n×uI)→ (Σ n : ℕ,X n×uI)→ Prop
 | glue (n : ℕ) (x : X n) : SeqTelRel j ⟨n,x,1⟩ ⟨n+1,j n x,0⟩
def Z7 (X : ℕ→ Type u) [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1))) : Type u :=
 Quot (SeqTelRel j)
instance instTopologicalSpaceSeqTel {X : ℕ→ Type u} [∀ n,tSp (X n)]
  (j : ∀ n,C(X n,X (n+1))) : tSp (Z7 X j) :=
 instTopologicalSpaceQuot
def Qg {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1)))
  (n : ℕ) (x : X n) (t : uI) : Z7 X j :=
 Quot.mk (SeqTelRel j) ⟨n,x,t⟩
lemma XK {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1)))
  (n : ℕ) (x : X n) :
  Qg j n x 1=Qg j (n+1) (j n x) 0 :=
 Quot.sound (SeqTelRel.glue n x)
lemma Q6 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  (j : ∀ n,C(X n,X (n+1))) (n : ℕ) :
  Continuous (fun p : X n×uI=>Qg j n p.1 p.2) :=
 continuous_quot_mk.comp (continuous_sigmaMk.comp (cF.prodMk cS))
def XG {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1)))
  {Y : Type*} [tSp Y]
  (f : ∀ n,X n×uI→ Y)
  (hf : ∀ n,Continuous (f n))
  (hglue : ∀ n x,f n (x,1)=f (n+1) (j n x,0)) :
  C(Z7 X j,Y) :=
 ⟨Quot.lift (fun p=>f p.1 p.2) (by rintro _ _ ⟨n,x⟩;exact hglue n x),
 continuous_quot_lift _ (continuous_sigma hf)⟩
lemma Zo {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1)))
  {Y : Type*} [tSp Y]
  (f : ∀ n,X n×uI→ Y) (hf : ∀ n,Continuous (f n))
  (hglue : ∀ n x,f n (x,1)=f (n+1) (j n x,0))
  (n : ℕ) (x : X n) (t : uI) :
  XG j f hf hglue (Qg j n x t)=f n (x,t):=rfl
def QX {X : ℕ→ Type u} [∀ n,tSp (X n)] (j : ∀ n,C(X n,X (n+1)))
  {Y : Type*} [tSp Y]
  (F : ∀ n,uI×(X n×uI)→ Y)
  (hglue : ∀ n s x,F n (s,x,1)=F (n+1) (s,j n x,0)) :
  uI×Z7 X j→ Y :=
 fun p=>Quot.lift (fun q=>F q.1 (p.1,q.2)) (by rintro _ _ ⟨n,x⟩;exact hglue n p.1 x) p.2
lemma QB {X : ℕ→ Type u} [∀ n,tSp (X n)]
  (j : ∀ n,C(X n,X (n+1))) {Y : Type*} [tSp Y]
  (F : ∀ n,uI×(X n×uI)→ Y)
  (hF : ∀ n,Continuous (F n))
  (hglue : ∀ n s x,F n (s,x,1)=F (n+1) (s,j n x,0)) :
  Continuous (QX j F hglue):=by
 let G : C(Z7 X j,C(uI,Y)) :=
  XG j
   (fun n q=>⟨fun s=>F n (s,q),(hF n).comp (cI.prodMk cK)⟩)
   (fun n=>(ContinuousMap.curry ⟨fun p : (X n×uI)×uI=>F n (p.2,p.1),
    (hF n).comp (cS.prodMk cF)⟩).continuous)
   (fun n x=>by ext s;exact hglue n s x)
 have heq : QX j F hglue=fun p=>G p.2 p.1:=by
  funext ⟨s,z⟩
  refine Quot.inductionOn z fun ⟨n,x,t⟩=>rfl
 rw [heq]
 exact continuous_eval.comp ((G.continuous.comp cS).prodMk cF)
end
section
variable {K : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
def Qh (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] (n : ℕ) :
  C(Qb K n,Qb K (n+1)) :=
 ⟨fun x=>⟨x.1,Xh (Nat.le_succ n) x.2⟩,cV.subtype_mk _⟩
abbrev Q30 (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] : Type u :=
 Z7 (fun n=>Qb K n) (Qh K)
def Q4h (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] :
  C(Q30 K,K) :=
 XG (Qh K)
  (fun _ p=>p.1.1)
  (fun _=>cV.comp cF)
  (fun _ _=>rfl)
def Q3r (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] :
  Set (K×ℝ) :=
 {p | 0≤ p.2∧∀ k : ℕ,p.2< (k+1 : ℝ)→ p.1∈Qb K k }
def ZK (p : Q3r K) : Q30 K :=
 let m:=Nat.floor p.1.2
 Qg (Qh K) m
  ⟨p.1.1,p.2.2 m (Nat.lt_floor_add_one p.1.2)⟩
  ⟨p.1.2 - (m : ℝ),sub_nonneg.mpr (Nat.floor_le p.2.1),
   by linarith [Nat.lt_floor_add_one p.1.2]⟩
omit [T2Space K] in
lemma Q50 (p : Q3r K) : Q4h K (ZK p)=p.1.1:=rfl
omit [T2Space K] in
lemma Z4 (p : Q3r K) (m : ℕ) (hm1 : (m : ℝ)≤ p.1.2)
  (hm2 : p.1.2≤ (m : ℝ)+1) (hx : p.1.1∈Qb K m) :
  ZK p=Qg (Qh K) m ⟨p.1.1,hx⟩
   ⟨p.1.2 - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
 by_cases hlt : p.1.2< (m : ℝ)+1
 ·have hfl : Nat.floor p.1.2=m:=(Nat.floor_eq_iff p.2.1).mpr ⟨hm1,hlt⟩
  dsimp only [ZK]
  generalize_proofs h1 h2 h3
  have hstep : ∀ (k : ℕ) (hk : k=m) (hmem : p.1.1∈Qb K k)
    (hb : p.1.2 - (k : ℝ)∈uI),
    Qg (Qh K) k ⟨p.1.1,hmem⟩ ⟨p.1.2 - (k : ℝ),hb⟩ =
     Qg (Qh K) m ⟨p.1.1,hx⟩ ⟨p.1.2 - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
   rintro _ rfl _ _;rfl
  exact hstep _ hfl h1 h2
 ·have heq : p.1.2=(m : ℝ)+1:=by linarith
  have hfl : Nat.floor p.1.2=m+1:=by
   rw [heq,← Nat.cast_succ,Nat.floor_natCast]
  dsimp only [ZK]
  have hstep : ∀ (k : ℕ) (hk : k=m+1) (hmem : p.1.1∈Qb K k)
    (hb : p.1.2 - (k : ℝ)∈uI),
    Qg (Qh K) k ⟨p.1.1,hmem⟩ ⟨p.1.2 - (k : ℝ),hb⟩ =
     Qg (Qh K) m ⟨p.1.1,hx⟩ ⟨p.1.2 - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
   rintro _ rfl hmem hb
   have h0 : (⟨p.1.2 - ((m+1 : ℕ) : ℝ),hb⟩ : uI)=0:=by
    apply sEx;change p.1.2 - ((m+1 : ℕ) : ℝ)=0
    rw [heq,Nat.cast_succ];ring
   have h1 : (⟨p.1.2 - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩ : uI)=1:=by
    apply sEx;change p.1.2 - (m : ℝ)=1
    rw [heq];ring
   rw [h0,h1,XK];rfl
  exact hstep _ hfl _ _
lemma Q1q : Continuous (ZK (K:=K)):=by
 rw [continuous_iff_continuousAt]
 intro p₀
 by_cases h0 : p₀.1.2=0
 ·let W : Set (Q3r K):={ p | p.1.2< 1 }
  have hW_open : IsOpen W:=isOpen_lt (cS.comp cV) cK
  have hp₀W : p₀∈W:=by change p₀.1.2< 1;linarith
  have hcont : ContinuousOn (ZK (K:=K)) W:=by
   rw [cDR]
   have hlt0 : ∀ p : W,p.1.1.2< ((0 : ℕ) : ℝ)+1:=fun p=>by
    have h : p.1.1.2< 1:=p.2;linarith
   have hf : Continuous (fun p : W=>Qg (Qh K) 0
     ⟨p.1.1.1,p.1.2.2 0 (hlt0 p)⟩
     ⟨p.1.1.2,p.1.2.1,le_of_lt p.2⟩) :=
    (Q6 (Qh K) 0).comp
     (((cF.comp (cV.comp cV)).subtype_mk _).prodMk
      ((cS.comp (cV.comp cV)).subtype_mk _))
   have heq : W.domRestrict (ZK (K:=K))=fun p : W=>Qg (Qh K) 0
     ⟨p.1.1.1,p.1.2.2 0 (hlt0 p)⟩ ⟨p.1.1.2,p.1.2.1,le_of_lt p.2⟩:=by
    funext p
    change ZK p.1=_
    have h:=Z4 p.1 0 (by simpa using p.1.2.1) (by have:=p.2;change p.1.1.2< 1 at this;linarith)
     (p.1.2.2 0 (hlt0 p))
    rw [h]
    congr 1;apply sEx;change p.1.1.2 - ((0 : ℕ) : ℝ)=p.1.1.2;simp
   exact heq ▸ hf
  exact hcont.continuousAt (hW_open.mem_nhds hp₀W)
 ·have hpos : 0< p₀.1.2:=lt_of_le_of_ne p₀.2.1 (Ne.symm h0)
  by_cases hint : (Nat.floor p₀.1.2 : ℝ)< p₀.1.2
  ·let m:=Nat.floor p₀.1.2
   let W : Set (Q3r K):={ p | (m : ℝ)< p.1.2∧p.1.2< (m : ℝ)+1 }
   have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (cS.comp cV)).inter
     (isOpen_lt (cS.comp cV) cK)
   have hp₀W : p₀∈W:=⟨hint,Nat.lt_floor_add_one p₀.1.2⟩
   have hcont : ContinuousOn (ZK (K:=K)) W:=by
    rw [cDR]
    have hf : Continuous (fun p : W=>Qg (Qh K) m
      ⟨p.1.1.1,p.1.2.2 m p.2.2⟩
      ⟨p.1.1.2 - (m : ℝ),sub_nonneg.mpr (le_of_lt p.2.1),by linarith [p.2.2]⟩) :=
     (Q6 (Qh K) m).comp
      (((cF.comp (cV.comp cV)).subtype_mk _).prodMk
       (((cS.comp (cV.comp cV)).sub cK).subtype_mk _))
    have heq : W.domRestrict (ZK (K:=K))=fun p : W=>Qg (Qh K) m
      ⟨p.1.1.1,p.1.2.2 m p.2.2⟩
      ⟨p.1.1.2 - (m : ℝ),sub_nonneg.mpr (le_of_lt p.2.1),by linarith [p.2.2]⟩:=by
     funext p
     exact Z4 p.1 m (le_of_lt p.2.1) (le_of_lt p.2.2) (p.1.2.2 m p.2.2)
    exact heq ▸ hf
   exact hcont.continuousAt (hW_open.mem_nhds hp₀W)
  ·have hfl_eq : p₀.1.2=(Nat.floor p₀.1.2 : ℝ) :=
    le_antisymm (not_lt.mp hint) (Nat.floor_le p₀.2.1)
   have hfl_pos : 0< Nat.floor p₀.1.2:=by
    by_contra hle;push Not at hle
    have hfz : Nat.floor p₀.1.2=0:=Nat.le_zero.mp hle
    rw [hfz,Nat.cast_zero] at hfl_eq;linarith
   obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfl_pos)
   have hp₀_val : p₀.1.2=(m : ℝ)+1:=by rw [hfl_eq,hm,Nat.cast_succ]
   let W : Set (Q3r K):={ p | (m : ℝ)< p.1.2∧p.1.2< (m : ℝ)+2 }
   have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (cS.comp cV)).inter
     (isOpen_lt (cS.comp cV) cK)
   have hp₀W : p₀∈W:=⟨by linarith,by linarith⟩
   have hcont : ContinuousOn (ZK (K:=K)) W:=by
    rw [cDR,continuous_iff_isClosed]
    intro C hC
    let S1 : Set W:={ p | p.1.1.2≤ (m : ℝ)+1∧p.1.1.1∈Qb K m }
    let S2 : Set W:={ p | (m : ℝ)+1≤ p.1.1.2 }
    have hS1 : IsClosed S1 :=
     (isClosed_le (cS.comp (cV.comp cV)) cK).inter
      ((Q4g m).preimage (cF.comp (cV.comp cV)))
    have hS2 : IsClosed S2 :=
     isClosed_le continuous_const (cS.comp (cV.comp cV))
    have hcov : ∀ p : W,p∈S1∨p∈S2:=fun p=>by
     by_cases hle : (m : ℝ)+1≤ p.1.1.2
     ·exact Or.inr hle
     ·push Not at hle
      exact Or.inl ⟨le_of_lt hle,p.1.2.2 m hle⟩
    have hsplit : (W.domRestrict (ZK (K:=K))) ⁻¹' C =
      ((W.domRestrict (ZK (K:=K))) ⁻¹' C∩S1) ∪
       ((W.domRestrict (ZK (K:=K))) ⁻¹' C∩S2):=by
     ext p;simp only [Set.mem_union,sIn,sPe]
     exact ⟨fun hp=>(hcov p).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
      fun h=>h.elim And.left And.left⟩
    rw [hsplit]
    refine IsClosed.union ?_ ?_
    ·have hf1 : Continuous (fun p : S1=>ZK p.1.1):=by
      have hg1 : Continuous (fun p : S1=>Qg (Qh K) m
        ⟨p.1.1.1.1,p.2.2⟩
        ⟨p.1.1.1.2 - (m : ℝ),sub_nonneg.mpr (le_of_lt p.1.2.1),by linarith [p.2.1]⟩) :=
       (Q6 (Qh K) m).comp
        (((cF.comp (cV.comp (cV.comp cV))).subtype_mk _).prodMk
         (((cS.comp (cV.comp (cV.comp cV))).sub cK).subtype_mk _))
      have heq : (fun p : S1=>ZK p.1.1)=fun p : S1=>Qg (Qh K) m
        ⟨p.1.1.1.1,p.2.2⟩
        ⟨p.1.1.1.2 - (m : ℝ),sub_nonneg.mpr (le_of_lt p.1.2.1),by linarith [p.2.1]⟩:=by
       funext p
       exact Z4 p.1.1 m (le_of_lt p.1.2.1) p.2.1 p.2.2
      exact heq ▸ hg1
     have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hf1)
     convert himg using 1
     ext p;simp only [sIn,sPe,sIm]
     exact ⟨fun ⟨hpC,hpS⟩=>⟨⟨p,hpS⟩,hpC,rfl⟩,fun ⟨⟨q,hqS⟩,hqC,hqp⟩=>hqp ▸ ⟨hqC,hqS⟩⟩
    ·have hge_S2 : ∀ p : S2,(m : ℝ)+1≤ p.1.1.1.2:=fun p=>p.2
     have hlt_S2 : ∀ p : S2,p.1.1.1.2< (m : ℝ)+2:=fun p=>p.1.2.2
     have hf2 : Continuous (fun p : S2=>ZK p.1.1):=by
      have hg2 : Continuous (fun p : S2=>Qg (Qh K) (m+1)
        ⟨p.1.1.1.1,p.1.1.2.2 (m+1) (by push_cast;linarith [hlt_S2 p])⟩
        ⟨p.1.1.1.2 - ((m+1 : ℕ) : ℝ),by push_cast;linarith [hge_S2 p],by push_cast;linarith [hlt_S2 p]⟩) :=
       (Q6 (Qh K) (m+1)).comp
        (((cF.comp (cV.comp (cV.comp cV))).subtype_mk _).prodMk
         (((cS.comp (cV.comp (cV.comp cV))).sub cK).subtype_mk _))
      have heq : (fun p : S2=>ZK p.1.1)=fun p : S2=>Qg (Qh K) (m+1)
        ⟨p.1.1.1.1,p.1.1.2.2 (m+1) (by push_cast;linarith [hlt_S2 p])⟩
        ⟨p.1.1.1.2 - ((m+1 : ℕ) : ℝ),by push_cast;linarith [hge_S2 p],by push_cast;linarith [hlt_S2 p]⟩:=by
       funext p
       exact Z4 p.1.1 (m+1)
        (by push_cast;exact hge_S2 p) (by push_cast;linarith [hlt_S2 p])
        (p.1.1.2.2 (m+1) (by push_cast;linarith [hlt_S2 p]))
      exact heq ▸ hg2
     have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hf2)
     convert himg using 1
     ext p;simp only [sIn,sPe,sIm]
     exact ⟨fun ⟨hpC,hpS⟩=>⟨⟨p,hpS⟩,hpC,rfl⟩,fun ⟨⟨q,hqS⟩,hqC,hqp⟩=>hqp ▸ ⟨hqC,hqS⟩⟩
   exact hcont.continuousAt (hW_open.mem_nhds hp₀W)
structure SkTelData (K : Type u) [tSp K] [Topology.CWComplex (sU : Set K)] (n : ℕ) where
 ht : C(Qb K n,ℝ)
 H : C(uI×Qb K n,Qb K n)
 ht_nonneg : ∀ x,0≤ ht x
 ht_le : ∀ x,ht x≤ (n : ℝ)
 H_one : ∀ x,H (1,x)=x
 H_valid : ∀ x (k : ℕ),ht x< (k+1 : ℝ)→ (H (0,x)).1∈Qb K k
def Q4x : SkTelData K 0 where
 ht:=ContinuousMap.const _ 0
 H:=⟨fun p=>p.2,cS⟩
 ht_nonneg _:=le_rfl
 ht_le _:=by norm_num
 H_one _:=rfl
 H_valid x k _:=Xh (Nat.zero_le k) x.2
def QQ {n : ℕ} (v : Fin (n+1)→ ℝ) (hv : 0< ‖v‖) :
  mS (0 : Fin (n+1)→ ℝ) 1 :=
 ⟨‖v‖⁻¹•v,by
  rw [mSm,dZR,norm_smul,norm_inv,norm_norm,
   inv_mul_cancel₀ (ne_of_gt hv)]⟩
def Xy {n : ℕ} (α : cwC K (n+1)) :
  mS (0 : Fin (n+1)→ ℝ) 1→ Qb K n :=
 fun u=>⟨cwM K (n+1) α u.1,Xu n α u.1 u.2⟩
omit [T2Space K] in
lemma Zp {n : ℕ} (α : cwC K (n+1)) :
  Continuous (Xy (K:=K) α):=by
 refine cMk ?_ _
 have hc:=cDR.mp (cwCO K (n+1) α)
 exact hc.comp (cMk continuous_subtype_val (fun u=>sSC u.2))
def Xn {n : ℕ} (α : cwC K (n+1))
  (v : mCB (0 : Fin (n+1)→ ℝ) 1) : Qb K (n+1) :=
 ⟨cwM K (n+1) α v.1,
  Q1 le_rfl α ⟨v.1,v.2,rfl⟩⟩
omit [T2Space K] in
lemma Q2z {n : ℕ} (α : cwC K (n+1)) :
  Continuous (Xn (K:=K) α) :=
 cMk
  (cDR.mp (cwCO K (n+1) α)) _
omit [T2Space K] in
lemma Q1a {n : ℕ}
  (α₁ α₂ : cwC K (n+1))
  (v₁ v₂ : Fin (n+1)→ ℝ)
  (hv₁ : v₁∈mB (0 : Fin (n+1)→ ℝ) 1)
  (hv₂ : v₂∈mB (0 : Fin (n+1)→ ℝ) 1)
  (hmap : cwM K (n+1) α₁ v₁ =
      cwM K (n+1) α₂ v₂) :
  α₁=α₂∧v₁=v₂:=by
 have hα : α₁=α₂:=by
  by_contra hne
  have hdisj:=cwPD K
   (sUn ⟨n+1,α₁⟩) (sUn ⟨n+1,α₂⟩)
   (fun heq=>hne (eq_of_heq ((Sigma.mk.inj_iff (a₁:=n+1) (a₂:=n+1)).mp heq).2))
  exact sDL.mp hdisj ⟨v₁,hv₁,hmap⟩ ⟨v₂,hv₂,rfl⟩
 subst hα
 have hinj:=(cwM K (n+1) α₁).injOn
 rw [cwSE K (n+1) α₁] at hinj
 exact ⟨rfl,hinj hv₁ hv₂ hmap⟩
def QT {n : ℕ} (D : SkTelData K n)
  (α : cwC K (n+1))
  (v : mCB (0 : Fin (n+1)→ ℝ) 1) : ℝ :=
 if h23 : ‖v.1‖≤ 2 / 3 then ((n+1 : ℕ) : ℝ)
 else (3 - 3*‖v.1‖)*((n+1 : ℕ) : ℝ)+(3*‖v.1‖ - 2)*D.ht (Xy α (QQ v.1 (by linarith)))
omit [T2Space K] in
lemma Q1z {n : ℕ} (D : SkTelData K n)
  (α : cwC K (n+1)) :
  Continuous (QT D α):=by
 let S1 : Set (mCB (0 : Fin (n+1)→ ℝ) 1):={ v | ‖v.1‖≤ 2 / 3 }
 let S2 : Set (mCB (0 : Fin (n+1)→ ℝ) 1):={ v | 2 / 3≤ ‖v.1‖ }
 have hS1 : IsClosed S1:=isClosed_le cV.norm cK
 have hS2 : IsClosed S2:=isClosed_le cK cV.norm
 rw [continuous_iff_isClosed]
 intro C hC
 have hsplit : QT D α ⁻¹' C=(QT D α ⁻¹' C∩S1)∪(QT D α ⁻¹' C∩S2):=by
  ext v;simp only [Set.mem_union,sIn,sPe]
  exact ⟨fun hv=>(le_total ‖v.1‖ (2 / 3)).elim (fun h1=>Or.inl ⟨hv,h1⟩) (fun h2=>Or.inr ⟨hv,h2⟩),
   fun h=>h.elim And.left And.left⟩
 rw [hsplit]
 refine IsClosed.union ?_ ?_
 ·have hc1 : Continuous (fun v : S1=>QT D α v.1):=by
   have heq : (fun v : S1=>QT D α v.1)=fun _=>((n+1 : ℕ) : ℝ):=by
    funext v;dsimp only [QT];rw [dif_pos (show ‖v.1.1‖≤ 2 / 3 from v.2)]
   exact heq ▸ cK
  have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
  convert himg using 1
  ext v;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨v,h2⟩,h1,rfl⟩,fun ⟨⟨w,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
 ·have huv : Continuous (fun v : S2=>QQ v.1.1 (by have:=v.2;change (2 / 3 : ℝ)≤ ‖v.1.1‖ at this;linarith)):=by
   refine cMk ?_ _
   have hv_c : Continuous (fun v : S2=>v.1.1):=cV.comp cV
   exact (hv_c.norm.inv₀ fun v=>by have:=v.2;change (2 / 3 : ℝ)≤ ‖v.1.1‖ at this;linarith).smul hv_c
  have hnorm : Continuous (fun v : S2=>‖v.1.1‖):=(cV.comp cV).norm
  have hg : Continuous (fun v : S2 =>
    (3 - 3*‖v.1.1‖)*((n+1 : ℕ) : ℝ) +
     (3*‖v.1.1‖ - 2)*D.ht (Xy α (QQ v.1.1 (by have:=v.2;change (2 / 3 : ℝ)≤ ‖v.1.1‖ at this;linarith)))) :=
   ((cK.sub (cK.mul hnorm)).mul cK).add
    (((cK.mul hnorm).sub cK).mul (D.ht.continuous.comp ((Zp α).comp huv)))
  have heq : (fun v : S2=>QT D α v.1)=fun v : S2 =>
    (3 - 3*‖v.1.1‖)*((n+1 : ℕ) : ℝ) +
     (3*‖v.1.1‖ - 2)*D.ht (Xy α (QQ v.1.1 (by have:=v.2;change (2 / 3 : ℝ)≤ ‖v.1.1‖ at this;linarith))):=by
   funext v
   have hge : (2 / 3 : ℝ)≤ ‖v.1.1‖:=v.2
   dsimp only [QT]
   by_cases hle : ‖v.1.1‖≤ 2 / 3
   ·rw [dif_pos hle]
    have h1 : 3 - 3*‖v.1.1‖=1:=by linarith
    have h0 : 3*‖v.1.1‖ - 2=0:=by linarith
    rw [h1,h0];ring
   ·rw [dif_neg hle]
  have hc2 : Continuous (fun v : S2=>QT D α v.1):=heq ▸ hg
  have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
  convert himg using 1
  ext v;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨v,h2⟩,h1,rfl⟩,fun ⟨⟨w,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
def X7 {n : ℕ} (D : SkTelData K n)
  (α : cwC K (n+1))
  (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) : Qb K (n+1) :=
 if h1 : ‖v.1‖≤ (1+2*(s : ℝ)) / 3 then
  Xn α ⟨(3 / (1+2*(s : ℝ)))•v.1,by
   rw [mCm,dZR,norm_smul,rNA]
   have hden : 0< 1+2*(s : ℝ):=by linarith [s.2.1]
   rw [abs_of_pos (div_pos (by norm_num) hden)]
   have hmul : 3*‖v.1‖≤ 1+2*(s : ℝ):=by linarith
   calc 3 / (1+2*(s : ℝ))*‖v.1‖=(3*‖v.1‖) / (1+2*(s : ℝ)):=by ring
    _≤ (1+2*(s : ℝ)) / (1+2*(s : ℝ)):=div_le_div_of_nonneg_right hmul (le_of_lt hden)
    _=1:=div_self (ne_of_gt hden)⟩
 else if h2 : ‖v.1‖≤ (2+(s : ℝ)) / 3 then
  Qh K n (D.H (Q0 (2+2*(s : ℝ) - 3*‖v.1‖),
   Xy α (QQ v.1 (by linarith [s.2.1]))))
 else
  Qh K n (D.H (s,Xy α (QQ v.1 (by linarith [s.2.1]))))
omit [T2Space K] in
lemma Q27 {n : ℕ} (D : SkTelData K n)
  (α : cwC K (n+1)) :
  Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>X7 D α p.2 p.1):=by
 let S1 : Set (mCB (0 : Fin (n+1)→ ℝ) 1×uI) :=
  {p | ‖p.1.1‖≤ (1+2*(p.2 : ℝ)) / 3 }
 let S2 : Set (mCB (0 : Fin (n+1)→ ℝ) 1×uI) :=
  {p | (1+2*(p.2 : ℝ)) / 3≤ ‖p.1.1‖ }
 have hnorm : Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>‖p.1.1‖) :=
  (cV.comp cF).norm
 have hthr : Continuous (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>(1+2*(p.2 : ℝ)) / 3) :=
  (cK.add (cK.mul (cV.comp cS))).div_const 3
 have hS1 : IsClosed S1:=isClosed_le hnorm hthr
 have hS2 : IsClosed S2:=isClosed_le hthr hnorm
 rw [continuous_iff_isClosed]
 intro C hC
 have hsplit : (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>X7 D α p.2 p.1) ⁻¹' C =
   ((fun p=>X7 D α p.2 p.1) ⁻¹' C∩S1)∪((fun p=>X7 D α p.2 p.1) ⁻¹' C∩S2):=by
  ext p;simp only [Set.mem_union,sIn,sPe]
  exact ⟨fun hp=>(le_total ‖p.1.1‖ ((1+2*(p.2 : ℝ)) / 3)).elim
   (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),fun h=>h.elim And.left And.left⟩
 rw [hsplit]
 refine IsClosed.union ?_ ?_
 ·have hc1 : Continuous (fun p : S1=>X7 D α p.1.2 p.1.1):=by
   have hg1 : Continuous (fun p : S1=>Xn α ⟨(3 / (1+2*(p.1.2 : ℝ)))•p.1.1.1,by
     rw [mCm,dZR,norm_smul,rNA]
     have hden : 0< 1+2*(p.1.2 : ℝ):=by linarith [p.1.2.2.1]
     rw [abs_of_pos (div_pos (by norm_num) hden)]
     have hmul : 3*‖p.1.1.1‖≤ 1+2*(p.1.2 : ℝ):=by have:=p.2;change ‖p.1.1.1‖≤ _ at this;linarith
     calc 3 / (1+2*(p.1.2 : ℝ))*‖p.1.1.1‖=(3*‖p.1.1.1‖) / (1+2*(p.1.2 : ℝ)):=by ring
      _≤ (1+2*(p.1.2 : ℝ)) / (1+2*(p.1.2 : ℝ)):=div_le_div_of_nonneg_right hmul (le_of_lt hden)
      _=1:=div_self (ne_of_gt hden)⟩) :=
    (Q2z α).comp (cMk
     ((cK.div
      (cK.add (cK.mul (cV.comp (cS.comp cV))))
      (fun p=>by change 1+2*(p.1.2 : ℝ)≠0;linarith [p.1.2.2.1])).smul
      (cV.comp (cF.comp cV))) _)
   have heq : (fun p : S1=>X7 D α p.1.2 p.1.1)=fun p : S1 =>
     Xn α ⟨(3 / (1+2*(p.1.2 : ℝ)))•p.1.1.1,by
      rw [mCm,dZR,norm_smul,rNA]
      have hden : 0< 1+2*(p.1.2 : ℝ):=by linarith [p.1.2.2.1]
      rw [abs_of_pos (div_pos (by norm_num) hden)]
      have hmul : 3*‖p.1.1.1‖≤ 1+2*(p.1.2 : ℝ):=by have:=p.2;change ‖p.1.1.1‖≤ _ at this;linarith
      calc 3 / (1+2*(p.1.2 : ℝ))*‖p.1.1.1‖=(3*‖p.1.1.1‖) / (1+2*(p.1.2 : ℝ)):=by ring
       _≤ (1+2*(p.1.2 : ℝ)) / (1+2*(p.1.2 : ℝ)):=div_le_div_of_nonneg_right hmul (le_of_lt hden)
       _=1:=div_self (ne_of_gt hden)⟩:=by
    funext p;dsimp only [X7];rw [dif_pos (show ‖p.1.1.1‖≤ (1+2*(p.1.2 : ℝ)) / 3 from p.2)]
   exact heq ▸ hg1
  have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
 ·have hposS2 : ∀ p : S2,0< ‖p.1.1.1‖:=fun p=>by
   have:=p.2;change (1+2*(p.1.2 : ℝ)) / 3≤ ‖p.1.1.1‖ at this;linarith [p.1.2.2.1]
  have huv : Continuous (fun p : S2=>QQ p.1.1.1 (hposS2 p)):=by
   refine cMk ?_ _
   have hv_c : Continuous (fun p : S2=>p.1.1.1) :=
    cV.comp (cF.comp cV)
   exact (hv_c.norm.inv₀ fun p=>ne_of_gt (hposS2 p)).smul hv_c
  have hnormS2 : Continuous (fun p : S2=>‖p.1.1.1‖):=hnorm.comp cV
  have hsS2 : Continuous (fun p : S2=>(p.1.2 : ℝ)) :=
   cV.comp (cS.comp cV)
  let g1 : S2→ Qb K (n+1):=fun p =>
   Qh K n (D.H (Q0 (2+2*(p.1.2 : ℝ) - 3*‖p.1.1.1‖),Xy α (QQ p.1.1.1 (hposS2 p))))
  let g2 : S2→ Qb K (n+1):=fun p =>
   Qh K n (D.H (p.1.2,Xy α (QQ p.1.1.1 (hposS2 p))))
  have hg1 : Continuous g1:=(Qh K n).continuous.comp (D.H.continuous.comp
   ((Q3.comp ((cK.add (cK.mul hsS2)).sub (cK.mul hnormS2))).prodMk
    ((Zp α).comp huv)))
  have hg2 : Continuous g2:=(Qh K n).continuous.comp (D.H.continuous.comp
   ((cS.comp cV).prodMk ((Zp α).comp huv)))
  have hg : Continuous (fun p : S2=>if ‖p.1.1.1‖≤ (2+(p.1.2 : ℝ)) / 3 then g1 p else g2 p) :=
   Continuous.if_le hg1 hg2 hnormS2 ((cK.add hsS2).div_const 3) fun p hp=>by
    dsimp only [g1,g2]
    have hcl : Q0 (2+2*(p.1.2 : ℝ) - 3*‖p.1.1.1‖)=p.1.2:=by
     apply sEx
     have heq : 2+2*(p.1.2 : ℝ) - 3*‖p.1.1.1‖=(p.1.2 : ℝ):=by linarith
     rw [heq,Qd p.1.2.2.1 p.1.2.2.2]
    rw [hcl]
  have heq : (fun p : S2=>X7 D α p.1.2 p.1.1) =
    fun p : S2=>if ‖p.1.1.1‖≤ (2+(p.1.2 : ℝ)) / 3 then g1 p else g2 p:=by
   funext p
   have hge : (1+2*(p.1.2 : ℝ)) / 3≤ ‖p.1.1.1‖:=p.2
   dsimp only [X7]
   by_cases h1 : ‖p.1.1.1‖≤ (1+2*(p.1.2 : ℝ)) / 3
   ·have hnorm_eq : ‖p.1.1.1‖=(1+2*(p.1.2 : ℝ)) / 3:=le_antisymm h1 hge
    have h2 : ‖p.1.1.1‖≤ (2+(p.1.2 : ℝ)) / 3:=by linarith [p.1.2.2.2]
    rw [dif_pos h1,if_pos h2]
    dsimp only [g1]
    have hcl1 : Q0 (2+2*(p.1.2 : ℝ) - 3*‖p.1.1.1‖)=1 :=
     Q2 (by linarith)
    rw [hcl1,D.H_one]
    apply sEx
    change cwM K (n+1) α ((3 / (1+2*(p.1.2 : ℝ)))•p.1.1.1) =
     cwM K (n+1) α (‖p.1.1.1‖⁻¹•p.1.1.1)
    refine cA (cwM K (n+1) α) (cA (·•p.1.1.1) ?_)
    rw [hnorm_eq,inv_div]
   ·rw [dif_neg h1]
    by_cases h2 : ‖p.1.1.1‖≤ (2+(p.1.2 : ℝ)) / 3
    ·rw [dif_pos h2,if_pos h2]
    ·rw [dif_neg h2,if_neg h2]
  have hc2 : Continuous (fun p : S2=>X7 D α p.1.2 p.1.1):=heq ▸ hg
  have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
def Q3p {n : ℕ} (D : SkTelData K n) :
  {D' : SkTelData K (n+1) //
   (∀ x : Qb K n,D'.ht (Qh K n x)=D.ht x) ∧
   (∀ s (x : Qb K n),(D'.H (s,Qh K n x)).1=(D.H (s,x)).1) }:=by
 classical
 let htFun (x : Qb K (n+1)) : ℝ :=
  if hx : x.1∈Qb K n then D.ht ⟨x.1,hx⟩
  else
   let h:=Qi n x hx
   QT D h.choose ⟨h.choose_spec.choose,bSC h.choose_spec.choose_spec.1⟩
 have hht_sk (x : Qb K n) : htFun (Qh K n x)=D.ht x:=by
  change (if hx : x.1∈Qb K n then D.ht ⟨x.1,hx⟩ else _)=D.ht x
  rw [dif_pos x.2]
 have hht_cell (α : cwC K (n+1))
   (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
   htFun (Xn α v)=QT D α v:=by
  by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
  ·have hnot : (Xn α v).1∉Qb K n:=fun hmem =>
    sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
   dsimp only [htFun];rw [dif_neg hnot]
   let h:=Qi n (Xn α v) hnot
   obtain ⟨hα,hv⟩:=Q1a h.choose α h.choose_spec.choose v.1
    h.choose_spec.choose_spec.1 hlt h.choose_spec.choose_spec.2
   have hpair : ∀ {α₁ α₂ : cwC K (n+1)}
     {v₁ v₂ : mCB (0 : Fin (n+1)→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ QT D α₁ v₁=QT D α₂ v₂:=by
    rintro _ _ _ _ rfl rfl;rfl
   exact hpair hα (sEx hv)
  ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
    linarith
   have hmem : (Xn α v).1∈Qb K n:=Xu n α v.1 hsph
   have hnv : ‖v.1‖=1:=by rwa [mSm,dZR] at hsph
   have huv : QQ v.1 (by linarith)=⟨v.1,hsph⟩:=by
    apply sEx;change ‖v.1‖⁻¹•v.1=v.1;rw [hnv,inv_one,one_smul]
   dsimp only [htFun,QT]
   rw [dif_pos hmem,dif_neg (by linarith),huv]
   have h0 : 3 - 3*‖v.1‖=0:=by linarith
   have h1 : 3*‖v.1‖ - 2=1:=by linarith
   rw [h0,h1];ring_nf;rfl
 have hht_cont : Continuous htFun:=by
  refine ZU (n+1) htFun fun m hm j=>?_
  by_cases hle : m≤ n
  ·have heq : (fun v : mCB (0 : Fin m→ ℝ) 1 =>
     htFun ⟨cwM K m j v.1,
      Q1 hm j ⟨v.1,v.2,rfl⟩⟩) =
     fun v=>D.ht ⟨cwM K m j v.1,
      Q1 hle j ⟨v.1,v.2,rfl⟩⟩ :=
    funext fun v=>hht_sk ⟨_,Q1 hle j ⟨v.1,v.2,rfl⟩⟩
   rw [heq]
   exact D.ht.continuous.comp (cMk
    (cDR.mp (cwCO K m j)) _)
  ·have hmeq : m=n+1:=by omega
   subst hmeq
   exact (funext fun v=>hht_cell j v) ▸ Q1z D j
 let HFun (p : uI×Qb K (n+1)) : Qb K (n+1) :=
  if hx : p.2.1∈Qb K n then Qh K n (D.H (p.1,⟨p.2.1,hx⟩))
  else
   let h:=Qi n p.2 hx
   X7 D h.choose p.1 ⟨h.choose_spec.choose,bSC h.choose_spec.choose_spec.1⟩
 have hH_sk (s : uI) (x : Qb K n) : HFun (s,Qh K n x)=Qh K n (D.H (s,x)):=by
  change (if hx : x.1∈Qb K n then Qh K n (D.H (s,⟨x.1,hx⟩)) else _)=Qh K n (D.H (s,x))
  rw [dif_pos x.2]
 have hH_cell (α : cwC K (n+1))
   (s : uI) (v : mCB (0 : Fin (n+1)→ ℝ) 1) :
   HFun (s,Xn α v)=X7 D α s v:=by
  by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
  ·have hnot : (Xn α v).1∉Qb K n:=fun hmem =>
    sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
   dsimp only [HFun];rw [dif_neg hnot]
   let h:=Qi n (Xn α v) hnot
   obtain ⟨hα,hv⟩:=Q1a h.choose α h.choose_spec.choose v.1
    h.choose_spec.choose_spec.1 hlt h.choose_spec.choose_spec.2
   have hpair : ∀ {α₁ α₂ : cwC K (n+1)}
     {v₁ v₂ : mCB (0 : Fin (n+1)→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ X7 D α₁ s v₁=X7 D α₂ s v₂:=by
    rintro _ _ _ _ rfl rfl;rfl
   exact hpair hα (sEx hv)
  ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
    linarith
   have hmem : (Xn α v).1∈Qb K n:=Xu n α v.1 hsph
   have hnv : ‖v.1‖=1:=by rwa [mSm,dZR] at hsph
   have huv : QQ v.1 (by linarith)=⟨v.1,hsph⟩:=by
    apply sEx;change ‖v.1‖⁻¹•v.1=v.1;rw [hnv,inv_one,one_smul]
   dsimp only [HFun,X7]
   rw [dif_pos hmem]
   by_cases hs1 : (s : ℝ)=1
   ·have hs1' : s=1:=sEx hs1
    subst hs1'
    rw [dif_pos (by change ‖v.1‖≤ (1+2*(1 : ℝ)) / 3;linarith),D.H_one]
    apply sEx
    change cwM K (n+1) α v.1 =
     cwM K (n+1) α ((3 / (1+2*((1 : uI) : ℝ)))•v.1)
    refine cA (cwM K (n+1) α) ?_
    have h33 : (3 / (1+2*((1 : uI) : ℝ)) : ℝ)=1:=by change (3 / (1+2*1) : ℝ)=1;norm_num
    rw [h33,one_smul]
   ·have hslt : (s : ℝ)< 1:=lt_of_le_of_ne s.2.2 hs1
    rw [dif_neg (by linarith),dif_neg (by linarith),huv];rfl
 have hH_cont : Continuous HFun:=by
  refine Xl (n+1) HFun fun m hm j=>?_
  by_cases hle : m≤ n
  ·have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HFun (p.2,⟨cwM K m j p.1.1,
      Q1 hm j ⟨p.1.1,p.1.2,rfl⟩⟩)) =
     fun p=>Qh K n (D.H (p.2,⟨cwM K m j p.1.1,
      Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩)) :=
    funext fun p=>hH_sk p.2 ⟨_,Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩
   rw [heq]
   have hm_c : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
     (⟨cwM K m j v.1,
      Q1 hle j ⟨v.1,v.2,rfl⟩⟩ : Qb K n)) :=
    cMk
     (cDR.mp (cwCO K m j)) _
   exact (Qh K n).continuous.comp (D.H.continuous.comp (cS.prodMk (hm_c.comp cF)))
  ·have hmeq : m=n+1:=by omega
   subst hmeq
   exact (funext fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI=>hH_cell j p.2 p.1) ▸ Q27 D j
 refine ⟨⟨⟨htFun,hht_cont⟩,⟨HFun,hH_cont⟩,?_,?_,?_,?_⟩,hht_sk,fun s x=>cA Subtype.val (hH_sk s x)⟩
 ·intro x
  by_cases hx : x.1∈Qb K n
  ·have hx' : Qh K n ⟨x.1,hx⟩=x:=sEx rfl
   rw [← hx'];change 0≤ htFun (Qh K n ⟨x.1,hx⟩);rw [hht_sk];exact D.ht_nonneg _
  ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
   have hxv' : Xn α ⟨v,bSC hv⟩=x:=sEx hxv
   rw [← hxv'];change htFun (Xn α ⟨v,_⟩) ≥ 0;rw [hht_cell]
   dsimp only [QT]
   split_ifs with h23
   ·positivity
   ·have hv1 : ‖v‖≤ 1:=by have h:=mBm.mp hv;rw [dZR] at h;linarith
    nlinarith [D.ht_nonneg (Xy α (QQ v (by linarith)))]
 ·intro x
  by_cases hx : x.1∈Qb K n
  ·have hx' : Qh K n ⟨x.1,hx⟩=x:=sEx rfl
   rw [← hx'];change htFun (Qh K n _)≤ _;rw [hht_sk]
   have:=D.ht_le ⟨x.1,hx⟩;push_cast;linarith
  ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
   have hxv' : Xn α ⟨v,bSC hv⟩=x:=sEx hxv
   rw [← hxv'];change htFun (Xn α ⟨v,_⟩)≤ _;rw [hht_cell]
   dsimp only [QT]
   split_ifs with h23
   ·exact le_rfl
   ·have hv1 : ‖v‖≤ 1:=by have h:=mBm.mp hv;rw [dZR] at h;linarith
    have hle:=D.ht_le (Xy α (QQ v (by linarith)))
    push_cast at hle ⊢;nlinarith
 ·intro x
  by_cases hx : x.1∈Qb K n
  ·have hx' : Qh K n ⟨x.1,hx⟩=x:=sEx rfl
   rw [← hx'];change HFun (1,Qh K n _)=_;rw [hH_sk,D.H_one]
  ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
   have hxv' : Xn α ⟨v,bSC hv⟩=x:=sEx hxv
   rw [← hxv'];change HFun (1,Xn α ⟨v,_⟩)=_;rw [hH_cell]
   dsimp only [X7]
   have hv1 : ‖v‖≤ 1:=by have h:=mBm.mp hv;rw [dZR] at h;linarith
   have hle1 : ‖v‖≤ (1+2*((1 : uI) : ℝ)) / 3:=by change ‖v‖≤ (1+2*1) / 3;linarith
   rw [dif_pos hle1]
   refine cA (Xn α) (sEx ?_)
   change (3 / (1+2*((1 : uI) : ℝ)))•v=v
   have h33 : (3 / (1+2*((1 : uI) : ℝ)) : ℝ)=1:=by change (3 / (1+2*1) : ℝ)=1;norm_num
   rw [h33,one_smul]
 ·intro x k hk
  by_cases hx : x.1∈Qb K n
  ·have hx' : Qh K n ⟨x.1,hx⟩=x:=sEx rfl
   rw [← hx'] at hk ⊢
   change htFun (Qh K n _)< _ at hk;rw [hht_sk] at hk
   change (HFun (0,Qh K n _)).1∈Qb K k;rw [hH_sk]
   exact D.H_valid ⟨x.1,hx⟩ k hk
  ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
   have hxv' : Xn α ⟨v,bSC hv⟩=x:=sEx hxv
   rw [← hxv'] at hk ⊢
   change htFun (Xn α ⟨v,_⟩)< _ at hk;rw [hht_cell] at hk
   change (HFun (0,Xn α ⟨v,_⟩)).1∈Qb K k;rw [hH_cell]
   dsimp only [QT] at hk
   by_cases h23 : ‖v‖≤ 2 / 3
   ·rw [dif_pos h23] at hk
    have hnk : n+1≤ k:=by
     have hlt : (n+1 : ℝ)< (k+1 : ℝ):=by exact_mod_cast hk
     have hnat : n+1< k+1:=by exact_mod_cast hlt
     omega
    exact Xh hnk (X7 D α 0 ⟨v,bSC hv⟩).2
   ·rw [dif_neg h23] at hk
    have hv1 : ‖v‖≤ 1:=by have h:=mBm.mp hv;rw [dZR] at h;linarith
    have hle_n : D.ht (Xy α (QQ v (by linarith)))≤ ((n+1 : ℕ) : ℝ):=by
     have:=D.ht_le (Xy α (QQ v (by linarith)));push_cast;linarith
    have hlt_bd : D.ht (Xy α (QQ v (by linarith)))< (k+1 : ℝ):=by nlinarith
    dsimp only [X7]
    have hnot1 : ¬ ‖v‖≤ (1+2*((0 : uI) : ℝ)) / 3:=by change ¬ ‖v‖≤ (1+2*0) / 3;linarith
    have hnot2 : ¬ ‖v‖≤ (2+((0 : uI) : ℝ)) / 3:=by change ¬ ‖v‖≤ (2+0) / 3;linarith
    rw [dif_neg hnot1,dif_neg hnot2]
    exact D.H_valid (Xy α (QQ v (by linarith))) k hlt_bd
def Xa : (n : ℕ)→ SkTelData K n
 | 0=>Q4x
 | n+1=>(Q3p (Xa n)).1
lemma Q3v (n : ℕ) (x : Qb K n) :
  (Xa (K:=K) (n+1)).ht (Qh K n x)=(Xa (K:=K) n).ht x :=
 (Q3p (Xa n)).2.1 x
lemma Q40 (n : ℕ) (s : uI) (x : Qb K n) :
  ((Xa (K:=K) (n+1)).H (s,Qh K n x)).1=((Xa (K:=K) n).H (s,x)).1 :=
 (Q3p (Xa n)).2.2 s x
lemma Q19 {m n : ℕ} (hmn : m≤ n) (x : K) (hm : x∈Qb K m) :
  (Xa (K:=K) n).ht ⟨x,Xh hmn hm⟩=(Xa (K:=K) m).ht ⟨x,hm⟩:=by
 induction hmn with
 | refl=>rfl
 | @step k hmk ih =>
  exact (Q3v k ⟨x,Xh hmk hm⟩).trans ih
lemma Q1l {m n : ℕ} (hmn : m≤ n) (s : uI) (x : K) (hm : x∈Qb K m) :
  ((Xa (K:=K) n).H (s,⟨x,Xh hmn hm⟩)).1=((Xa (K:=K) m).H (s,⟨x,hm⟩)).1:=by
 induction hmn with
 | refl=>rfl
 | @step k hmk ih =>
  exact (Q40 k s ⟨x,Xh hmk hm⟩).trans ih
omit [T2Space K] in
lemma Xs (x : K) : ∃ n : ℕ,x∈Qb K n:=by
 have hx : x∈⋃ m,⋃ j,↑(cwM K m j) '' mCB 0 1:=by
  rw [Topology.CWComplex.union' (C:=(sU : Set K))];exact sUn x
 rcases sIU.mp hx with ⟨m,hm⟩
 rcases sIU.mp hm with ⟨j,hj⟩
 exact ⟨m,Q1 le_rfl j hj⟩
def Q1n : ContinuousMap.HomotopyEquiv K (Q30 K):=by
 classical
 let htG (x : K) : ℝ :=
  let h:=Xs x
  (Xa (K:=K) h.choose).ht ⟨x,h.choose_spec⟩
 let HG (p : uI×K) : K :=
  let h:=Xs p.2
  ((Xa (K:=K) h.choose).H (p.1,⟨p.2,h.choose_spec⟩)).1
 have hhtG_eq : ∀ (n : ℕ) (x : K) (hx : x∈Qb K n),htG x=(Xa (K:=K) n).ht ⟨x,hx⟩:=by
  intro n x hx
  dsimp only [htG]
  let m:=(Xs x).choose
  have hm : x∈Qb K m:=(Xs x).choose_spec
  rcases le_total m n with hmn | hnm
  ·exact (Q19 hmn x hm).symm
  ·exact Q19 hnm x hx
 have hHG_eq : ∀ (n : ℕ) (s : uI) (x : K) (hx : x∈Qb K n),
   HG (s,x)=((Xa (K:=K) n).H (s,⟨x,hx⟩)).1:=by
  intro n s x hx
  dsimp only [HG]
  let m:=(Xs x).choose
  have hm : x∈Qb K m:=(Xs x).choose_spec
  rcases le_total m n with hmn | hnm
  ·exact (Q1l hmn s x hm).symm
  ·exact Q1l hnm s x hx
 have hhtG_cont : Continuous htG:=by
  refine Q1k htG fun m j=>?_
  have heq : (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    htG (cwM K m j v.1)) =
    fun v=>(Xa (K:=K) m).ht ⟨cwM K m j v.1,
     Q1 le_rfl j ⟨v.1,v.2,rfl⟩⟩ :=
   funext fun v=>hhtG_eq m _ (Q1 le_rfl j ⟨v.1,v.2,rfl⟩)
  rw [heq]
  exact (Xa (K:=K) m).ht.continuous.comp (cMk
   (cDR.mp (cwCO K m j)) _)
 have hHG_cont : Continuous HG:=by
  refine Zi HG fun m j=>?_
  have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
    HG (p.2,cwM K m j p.1.1)) =
    fun p=>((Xa (K:=K) m).H (p.2,⟨cwM K m j p.1.1,
     Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩⟩)).1 :=
   funext fun p=>hHG_eq m p.2 _ (Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩)
  rw [heq]
  have hm_c : Continuous (fun v : mCB (0 : Fin m→ ℝ) 1 =>
    (⟨cwM K m j v.1,
     Q1 le_rfl j ⟨v.1,v.2,rfl⟩⟩ : Qb K m)) :=
   cMk
    (cDR.mp (cwCO K m j)) _
  exact cV.comp ((Xa (K:=K) m).H.continuous.comp (cS.prodMk (hm_c.comp cF)))
 have hhtG_nn : ∀ x : K,0≤ htG x:=fun x=>by
  obtain ⟨n,hx⟩:=Xs x;rw [hhtG_eq n x hx];exact (Xa n).ht_nonneg _
 have hhtG_le : ∀ (n : ℕ) (x : Qb K n),htG x.1≤ (n : ℝ):=fun n x=>by
  rw [hhtG_eq n x.1 x.2];exact (Xa n).ht_le x
 have hHG_one : ∀ x : K,HG (1,x)=x:=fun x=>by
  obtain ⟨n,hx⟩:=Xs x;rw [hHG_eq n 1 x hx,(Xa n).H_one]
 have hHG_mem : ∀ (n : ℕ) (s : uI) (x : Qb K n),HG (s,x.1)∈Qb K n:=fun n s x=>by
  rw [hHG_eq n s x.1 x.2];exact ((Xa n).H (s,x)).2
 have hHG_valid : ∀ (x : K) (k : ℕ),htG x< (k+1 : ℝ)→ HG (0,x)∈Qb K k:=fun x k hk=>by
  obtain ⟨n,hx⟩:=Xs x
  rw [hhtG_eq n x hx] at hk;rw [hHG_eq n 0 x hx]
  exact (Xa n).H_valid ⟨x,hx⟩ k hk
 let sMap : C(K,Q30 K) :=
  ⟨fun x=>ZK ⟨(HG (0,x),htG x),hhtG_nn x,hHG_valid x⟩,
  Q1q.comp (cMk
   ((hHG_cont.comp (cK.prodMk cI)).prodMk hhtG_cont) _)⟩
 let pMap : C(Q30 K,K):=Q4h K
 have hleft : cH (pMap.comp sMap) (cId K) :=
  {toFun:=HG
   continuous_toFun:=hHG_cont
   map_zero_left:=fun _=>rfl
   map_one_left:=hHG_one }
 let midMap : C(Q30 K,Q30 K) :=
  XG (Qh K)
   (fun n p=>Qg (Qh K) n ⟨HG (0,p.1.1),hHG_mem n 0 p.1⟩ p.2)
   (fun n=>(Q6 (Qh K) n).comp
    (((hHG_cont.comp (cK.prodMk (cV.comp cF))).subtype_mk _).prodMk cS))
   (fun n x=>XK (Qh K) n ⟨HG (0,x.1),hHG_mem n 0 x⟩)
 let F1 (n : ℕ) (q : uI×(Qb K n×uI)) : Q30 K :=
  let u:=q.1;let x:=q.2.1;let t:=q.2.2
  let h:=(1 - (u : ℝ))*htG x.1+(u : ℝ)*((n : ℝ)+(t : ℝ))
  ZK ⟨(HG (0,x.1),h),
   add_nonneg (mul_nonneg (by linarith [u.2.2]) (hhtG_nn x.1)) (mul_nonneg u.2.1 (add_nonneg (Nat.cast_nonneg n) t.2.1)),
   fun k hk=>hHG_valid x.1 k (by
    have hle : htG x.1≤ (n : ℝ)+(t : ℝ):=by linarith [hhtG_le n x,t.2.1]
    nlinarith [u.2.1,u.2.2])⟩
 have hF1_cont : ∀ n,Continuous (F1 n):=fun n =>
  Q1q.comp (cMk
   ((hHG_cont.comp (cK.prodMk (cV.comp (cF.comp cS)))).prodMk
    (((cK.sub (cV.comp cF)).mul
     (hhtG_cont.comp (cV.comp (cF.comp cS)))).add
     ((cV.comp cF).mul
      (cK.add (cV.comp (cS.comp cS)))))) _)
 have hF1_glue : ∀ n s x,F1 n (s,x,1)=F1 (n+1) (s,Qh K n x,0):=fun n s x=>by
  dsimp only [F1]
  refine cA ZK (sEx (Prod.ext rfl ?_))
  change (1 - (s : ℝ))*htG x.1+(s : ℝ)*((n : ℝ)+((1 : uI) : ℝ)) =
   (1 - (s : ℝ))*htG x.1+(s : ℝ)*(((n+1 : ℕ) : ℝ)+((0 : uI) : ℝ))
  push_cast;simp
 let HA : cH (sMap.comp pMap) midMap :=
  {toFun:=QX (Qh K) F1 hF1_glue
   continuous_toFun:=QB (Qh K) F1 hF1_cont hF1_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨n,x,t⟩=>by
    change F1 n (0,x,t)=sMap (pMap (Qg (Qh K) n x t))
    dsimp only [F1,sMap,pMap]
    refine cA ZK (sEx (Prod.ext rfl ?_))
    change (1 - ((0 : uI) : ℝ))*htG x.1+((0 : uI) : ℝ)*((n : ℝ)+(t : ℝ))=htG x.1
    change (1 - (0 : ℝ))*htG x.1+0*((n : ℝ)+(t : ℝ))=htG x.1;ring
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨n,x,t⟩=>by
    change F1 n (1,x,t)=midMap (Qg (Qh K) n x t)
    dsimp only [F1,midMap]
    have hh : (1 - ((1 : uI) : ℝ))*htG x.1+((1 : uI) : ℝ)*((n : ℝ)+(t : ℝ)) =
      (n : ℝ)+(t : ℝ):=by
     change (1 - (1 : ℝ))*htG x.1+1*((n : ℝ)+(t : ℝ))=(n : ℝ)+(t : ℝ);ring
    rw [Z4 _ n (by linarith [t.2.1])
     (by linarith [t.2.2]) (hHG_mem n 0 x)]
    congr 1;apply sEx
    change ((1 - ((1 : uI) : ℝ))*htG x.1+((1 : uI) : ℝ)*((n : ℝ)+(t : ℝ))) - (n : ℝ)=(t : ℝ)
    rw [hh];ring }
 let F2 (n : ℕ) (q : uI×(Qb K n×uI)) : Q30 K :=
  Qg (Qh K) n ⟨HG (q.1,q.2.1.1),hHG_mem n q.1 q.2.1⟩ q.2.2
 have hF2_cont : ∀ n,Continuous (F2 n):=fun n =>
  (Q6 (Qh K) n).comp
   (((hHG_cont.comp (cF.prodMk (cV.comp (cF.comp cS)))).subtype_mk _).prodMk
    (cS.comp cS))
 have hF2_glue : ∀ n s x,F2 n (s,x,1)=F2 (n+1) (s,Qh K n x,0):=fun n s x =>
  XK (Qh K) n ⟨HG (s,x.1),hHG_mem n s x⟩
 let HB : cH midMap (cId (Q30 K)) :=
  {toFun:=QX (Qh K) F2 hF2_glue
   continuous_toFun:=QB (Qh K) F2 hF2_cont hF2_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨_,_,_⟩=>rfl
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨n,x,t⟩=>by
    change Qg (Qh K) n ⟨HG (1,x.1),hHG_mem n 1 x⟩ t=Qg (Qh K) n x t
    congr 1;exact sEx (hHG_one x.1) }
 exact ⟨sMap,pMap,⟨hleft⟩,⟨HA.trans HB⟩⟩
end
section
lemma Q2p {X Y : Type*} [tSp X] [tSp Y]
  {U : Set Y} (hU : IsOpen U) {F : X×uI→ Y} (hF : Continuous F) :
  IsOpen { x : X | ∀ t : uI,F (x,t)∈U }:=by
 rw [isOpen_iff_mem_nhds]
 intro x hx
 have hsub : {x}×ˢ(sU : Set uI)⊆F ⁻¹' U:=by
  rintro ⟨x',t⟩ ⟨hx',_⟩
  have hx'' : x'=x:=Set.mem_singleton_iff.mp hx'
  subst hx''
  exact hx t
 obtain ⟨V,W,hV,_,hxV,hW,hVW⟩ :=
  generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hF) hsub
 refine Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) ?_
 intro x' hx' t
 exact hVW ⟨hx',hW (sUn t)⟩
structure SeqOpenData (X : ℕ→ Type u) [∀ n,tSp (X n)]
  (j : ∀ n,C(X n,X (n+1))) where
 E : ℕ→ Type u
 hNE : ∀ n,NormedAddCommGroup (E n)
 hSE : ∀ n,NormedSpace ℝ (E n)
 U : ∀ n,Set (E n)
 hU : ∀ n,IsOpen (U n)
 i : ∀ n,C(X n,U n)
 r : ∀ n,C(U n,X n)
 H : ∀ n,cH ((r n).comp (i n)) (cId (X n))
local instance instNESeqOpenData {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (n : ℕ) : NormedAddCommGroup (D.E n):=D.hNE n
local instance instSESeqOpenData {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (n : ℕ) : NormedSpace ℝ (D.E n):=D.hSE n
abbrev Q2a {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) : Type u :=
 ℝ×lp D.E ⊤
def Z9 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) : Set (Q2a D) :=
 {p | (-1 / 4 : ℝ)< p.1 ∧
  (∀ n : ℕ,(n : ℝ) - 1 / 4≤ p.1→ p.1≤ (n : ℝ)+7 / 8→ (p.2 : ∀ k,D.E k) n∈D.U n) ∧
  (∀ n : ℕ,(n : ℝ)+5 / 8≤ p.1→ p.1≤ (n : ℝ)+7 / 8 →
   ∀ hmem : (p.2 : ∀ k,D.E k) n∈D.U n,∀ s : uI,
    (1 - (s : ℝ))•(D.i (n+1) (j n (D.r n ⟨(p.2 : ∀ k,D.E k) n,hmem⟩))).1 +
     (s : ℝ)•(p.2 : ∀ k,D.E k) (n+1)∈D.U (n+1)) }
lemma Q45 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) :
  IsOpen (Z9 D):=by
 rw [isOpen_iff_mem_nhds]
 intro p₀ hp₀
 let M : ℕ:=Nat.floor (max 0 p₀.1)+2
 have hp₀M : p₀.1+1 / 8< (M : ℝ) - 1 / 4:=by
  have h1 : max 0 p₀.1< (Nat.floor (max 0 p₀.1) : ℝ)+1:=Nat.lt_floor_add_one _
  have h2 : p₀.1≤ max 0 p₀.1:=le_max_right 0 p₀.1
  dsimp only [M];push_cast;linarith
 let N0 : Set (Q2a D):={ p | (-1 / 4 : ℝ)< p.1∧p.1< p₀.1+1 / 8 }
 have hN0_open : IsOpen N0 :=
  (isOpen_lt cK cF).inter (isOpen_lt cF cK)
 have hp₀N0 : p₀∈N0:=⟨hp₀.1,by linarith⟩
 have hcond2 : ∀ n : ℕ,∃ V : Set (Q2a D),IsOpen V∧p₀∈V ∧
   ∀ p∈V,(n : ℝ) - 1 / 4≤ p.1→ p.1≤ (n : ℝ)+7 / 8→ (p.2 : ∀ k,D.E k) n∈D.U n:=fun n=>by
  by_cases h1 : p₀.1< (n : ℝ) - 1 / 4
  ·exact ⟨{ p | p.1< (n : ℝ) - 1 / 4 },isOpen_lt cF cK,h1,fun p hp hge _=>by linarith [show p.1< (n : ℝ) - 1 / 4 from hp]⟩
  ·by_cases h2 : (n : ℝ)+7 / 8< p₀.1
   ·exact ⟨{ p | (n : ℝ)+7 / 8< p.1 },isOpen_lt cK cF,h2,fun p hp _ hle=>by linarith [show (n : ℝ)+7 / 8< p.1 from hp]⟩
   ·exact ⟨{ p | (p.2 : ∀ k,D.E k) n∈D.U n },
     (D.hU n).preimage ((Qu n).comp cS),
     hp₀.2.1 n (not_lt.mp h1) (not_lt.mp h2),fun p hp _ _=>hp⟩
 have hcond3 : ∀ n : ℕ,∃ V : Set (Q2a D),IsOpen V∧p₀∈V ∧
   ∀ p∈V,(n : ℝ)+5 / 8≤ p.1→ p.1≤ (n : ℝ)+7 / 8 →
    ∀ hmem : (p.2 : ∀ k,D.E k) n∈D.U n,∀ s : uI,
     (1 - (s : ℝ))•(D.i (n+1) (j n (D.r n ⟨(p.2 : ∀ k,D.E k) n,hmem⟩))).1 +
      (s : ℝ)•(p.2 : ∀ k,D.E k) (n+1)∈D.U (n+1):=fun n=>by
  by_cases h1 : p₀.1< (n : ℝ)+5 / 8
  ·exact ⟨{ p | p.1< (n : ℝ)+5 / 8 },isOpen_lt cF cK,h1,fun p hp hge _ _ _=>by linarith [show p.1< (n : ℝ)+5 / 8 from hp]⟩
  ·by_cases h2 : (n : ℝ)+7 / 8< p₀.1
   ·exact ⟨{ p | (n : ℝ)+7 / 8< p.1 },isOpen_lt cK cF,h2,fun p hp _ hle _ _=>by linarith [show (n : ℝ)+7 / 8< p.1 from hp]⟩
   ·have hp₀U : (p₀.2 : ∀ k,D.E k) n∈D.U n:=hp₀.2.1 n (by linarith [not_lt.mp h1]) (not_lt.mp h2)
    let O : Set (Q2a D):={ p | (p.2 : ∀ k,D.E k) n∈D.U n }
    have hO_open : IsOpen O:=(D.hU n).preimage ((Qu n).comp cS)
    let S : Set O:={ p | ∀ s : uI,
     (1 - (s : ℝ))•(D.i (n+1) (j n (D.r n ⟨(p.1.2 : ∀ k,D.E k) n,p.2⟩))).1 +
      (s : ℝ)•(p.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1) }
    have hS_open : IsOpen S:=Q2p (D.hU (n+1))
     (F:=fun q : O×uI =>
      (1 - (q.2 : ℝ))•(D.i (n+1) (j n (D.r n ⟨(q.1.1.2 : ∀ k,D.E k) n,q.1.2⟩))).1 +
       (q.2 : ℝ)•(q.1.1.2 : ∀ k,D.E k) (n+1))
     ((((continuous_const (y:=(1 : ℝ))).sub (cV.comp cS)).smul
      (cV.comp ((D.i (n+1)).continuous.comp ((j n).continuous.comp
       ((D.r n).continuous.comp (((Qu n).comp (cS.comp (cV.comp cF))).subtype_mk fun q=>q.1.2)))))).add
      ((cV.comp cS).smul
       ((Qu (n+1)).comp (cS.comp (cV.comp cF)))))
    refine ⟨Subtype.val '' S,hO_open.isOpenMap_subtype_val S hS_open,
     ⟨⟨p₀,hp₀U⟩,hp₀.2.2 n (not_lt.mp h1) (not_lt.mp h2) hp₀U,rfl⟩,?_⟩
    rintro p ⟨⟨q,hqO⟩,hqS,rfl⟩ _ _ _ s
    exact hqS s
 choose V2 hV2_open hp₀V2 hV2_prop using hcond2
 choose V3 hV3_open hp₀V3 hV3_prop using hcond3
 let V : Set (Q2a D):=N0∩(⋂ n∈Finset.range M,V2 n)∩(⋂ n∈Finset.range M,V3 n)
 have hV_open : IsOpen V :=
  (hN0_open.inter (isOpen_biInter_finset fun n _=>hV2_open n)).inter
   (isOpen_biInter_finset fun n _=>hV3_open n)
 have hp₀V : p₀∈V:=⟨⟨hp₀N0,Set.mem_iInter₂.mpr fun n _=>hp₀V2 n⟩,Set.mem_iInter₂.mpr fun n _=>hp₀V3 n⟩
 refine Filter.mem_of_superset (hV_open.mem_nhds hp₀V) ?_
 rintro p ⟨⟨hpN,hp2⟩,hp3⟩
 refine ⟨hpN.1,fun n h1 h2=>?_,fun n h1 h2 hmem s=>?_⟩
 ·by_cases hlt : n< M
  ·exact hV2_prop n p (Set.mem_iInter₂.mp hp2 n (Finset.mem_range.mpr hlt)) h1 h2
  ·have hge : (M : ℝ)≤ (n : ℝ):=by exact_mod_cast (not_lt.mp hlt)
   linarith [hpN.2]
 ·by_cases hlt : n< M
  ·exact hV3_prop n p (Set.mem_iInter₂.mp hp3 n (Finset.mem_range.mpr hlt)) h1 h2 hmem s
  ·have hge : (M : ℝ)≤ (n : ℝ):=by exact_mod_cast (not_lt.mp hlt)
   linarith [hpN.2]
def XA {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (p : X n×uI) : Q2a D :=
 let a : ℝ:=(Q0 (8*(1 - (p.2 : ℝ))) : ℝ)
 let b : ℝ:=(Q0 (8*((p.2 : ℝ) - 1 / 2)) : ℝ)
 let c : uI:=Q0 (8*((p.2 : ℝ) - 7 / 8))
 ((n : ℝ)+(p.2 : ℝ),
 lp.single (E:=D.E) ⊤ n (a•(D.i n p.1).1) +
  lp.single (E:=D.E) ⊤ (n+1) (b•(D.i (n+1) (j n (D.H n (c,p.1)))).1))
lemma Q0q {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (x : X n) (τ : uI) (k : ℕ) :
  ((XA D n (x,τ)).2 : ∀ m,D.E m) k =
   ((lp.single (E:=D.E) ⊤ n ((Q0 (8*(1 - (τ : ℝ))) : ℝ)•(D.i n x).1) : ∀ m,D.E m) k) +
   ((lp.single (E:=D.E) ⊤ (n+1) ((Q0 (8*((τ : ℝ) - 1 / 2)) : ℝ) •
    (D.i (n+1) (j n (D.H n (Q0 (8*((τ : ℝ) - 7 / 8)),x)))).1) : ∀ m,D.E m) k):=rfl
lemma Q1b {E : ℕ→ Type u} [∀ n,NormedAddCommGroup (E n)] (n : ℕ) (x : E n) :
  ((lp.single (E:=E) ⊤ n x : lp E ⊤) : ∀ m,E m) n=x:=by
 rw [lp.single_apply,Pi.single_eq_same]
lemma Q1d {E : ℕ→ Type u} [∀ n,NormedAddCommGroup (E n)]
  {n k : ℕ} (hne : k≠n) (x : E n) :
  ((lp.single (E:=E) ⊤ n x : lp E ⊤) : ∀ m,E m) k=0:=by
 rw [lp.single_apply,Pi.single_eq_of_ne hne]
lemma Z3 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (x : X n) (τ : uI) :
  ((XA D n (x,τ)).2 : ∀ m,D.E m) n =
   (Q0 (8*(1 - (τ : ℝ))) : ℝ)•(D.i n x).1:=by
 rw [Q0q,Q1b,Q1d (by omega : n≠n+1),add_zero]
lemma Zv {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (x : X n) (τ : uI) :
  ((XA D n (x,τ)).2 : ∀ m,D.E m) (n+1) =
   (Q0 (8*((τ : ℝ) - 1 / 2)) : ℝ) •
    (D.i (n+1) (j n (D.H n (Q0 (8*((τ : ℝ) - 7 / 8)),x)))).1:=by
 rw [Q0q,Q1d (by omega : n+1≠n),Q1b,zero_add]
lemma Q4m {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (n : ℕ) (x : X n) :
  XA D n (x,1)=XA D (n+1) (j n x,0):=by
 apply Prod.ext
 ·change (n : ℝ)+((1 : uI) : ℝ)=((n+1 : ℕ) : ℝ)+((0 : uI) : ℝ)
  push_cast;simp
 ·ext k
  rw [Q0q,Q0q]
  have ha1 : Q0 (8*(1 - ((1 : uI) : ℝ)))=0 :=
   Q4 (by change 8*(1 - (1 : ℝ))≤ 0;norm_num)
  have hb1 : Q0 (8*(((1 : uI) : ℝ) - 1 / 2))=1 :=
   Q2 (by change (1 : ℝ)≤ 8*((1 : ℝ) - 1 / 2);norm_num)
  have hc1 : Q0 (8*(((1 : uI) : ℝ) - 7 / 8))=1 :=
   Q2 (by change (1 : ℝ)≤ 8*((1 : ℝ) - 7 / 8);norm_num)
  have ha0 : Q0 (8*(1 - ((0 : uI) : ℝ)))=1 :=
   Q2 (by change (1 : ℝ)≤ 8*(1 - (0 : ℝ));norm_num)
  have hb0 : Q0 (8*(((0 : uI) : ℝ) - 1 / 2))=0 :=
   Q4 (by change 8*((0 : ℝ) - 1 / 2)≤ 0;norm_num)
  rw [ha1,hb1,hc1,ha0,hb0,(D.H n).apply_one]
  change ((lp.single (E:=D.E) ⊤ n ((0 : ℝ)•_) : ∀ m,D.E m) k) +
    ((lp.single (E:=D.E) ⊤ (n+1) ((1 : ℝ)•(D.i (n+1) (j n x)).1) : ∀ m,D.E m) k) =
   ((lp.single (E:=D.E) ⊤ (n+1) ((1 : ℝ)•(D.i (n+1) (j n x)).1) : ∀ m,D.E m) k) +
    ((lp.single (E:=D.E) ⊤ (n+1+1) ((0 : ℝ)•_) : ∀ m,D.E m) k)
  rw [zero_smul,zero_smul,lp.single_zero,lp.single_zero]
  change 0+_=_+0
  rw [zero_add,add_zero]
lemma Q2e {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (p : X n×uI) : XA D n p∈Z9 D:=by
 rcases p with ⟨x,τ⟩
 refine ⟨by change (-1 / 4 : ℝ)< (n : ℝ)+(τ : ℝ);linarith [τ.2.1],fun k hk1 hk2=>?_,fun k hk1 hk2 hmem s=>?_⟩
 ·change (k : ℝ) - 1 / 4≤ (n : ℝ)+(τ : ℝ) at hk1
  change (n : ℝ)+(τ : ℝ)≤ (k : ℝ)+7 / 8 at hk2
  have hkn : k=n∨k=n+1:=by
   have h1 : (k : ℝ)< (n : ℝ)+2:=by linarith [τ.2.2]
   have h2 : (n : ℝ)< (k : ℝ)+1:=by linarith [τ.2.1]
   have h1' : k< n+2:=by exact_mod_cast h1
   have h2' : n< k+1:=by exact_mod_cast h2
   omega
  rcases hkn with rfl | rfl
  ·rw [Z3]
   have ha : Q0 (8*(1 - (τ : ℝ)))=1:=Q2 (by linarith)
   rw [ha];change (1 : ℝ)•(D.i k x).1∈D.U k;rw [one_smul];exact (D.i k x).2
  ·rw [Zv]
   have hb : Q0 (8*((τ : ℝ) - 1 / 2))=1:=by
    apply Q2;push_cast at hk1;linarith
   rw [hb];change (1 : ℝ)•_∈D.U (n+1);rw [one_smul];exact (D.i (n+1) _).2
 ·change (k : ℝ)+5 / 8≤ (n : ℝ)+(τ : ℝ) at hk1
  change (n : ℝ)+(τ : ℝ)≤ (k : ℝ)+7 / 8 at hk2
  have hkn : k=n:=by
   have h1 : (k : ℝ)< (n : ℝ)+1:=by linarith [τ.2.2]
   have h2 : (n : ℝ)< (k : ℝ)+1:=by linarith [τ.2.1]
   have h1' : k< n+1:=by exact_mod_cast h1
   have h2' : n< k+1:=by exact_mod_cast h2
   omega
  subst hkn
  have ha : Q0 (8*(1 - (τ : ℝ)))=1:=Q2 (by linarith)
  have hb : Q0 (8*((τ : ℝ) - 1 / 2))=1:=Q2 (by linarith)
  have hc : Q0 (8*((τ : ℝ) - 7 / 8))=0:=Q4 (by linarith)
  have hv1 : ((XA D k (x,τ)).2 : ∀ m,D.E m) k=(D.i k x).1:=by
   rw [Z3,ha];change (1 : ℝ)•_=_;rw [one_smul]
  have hv2 : ((XA D k (x,τ)).2 : ∀ m,D.E m) (k+1)=(D.i (k+1) (j k (D.r k (D.i k x)))).1:=by
   rw [Zv,hb,hc,(D.H k).apply_zero]
   change (1 : ℝ)•(D.i (k+1) (j k (D.r k (D.i k x)))).1=_;rw [one_smul]
  have hsub : (⟨((XA D k (x,τ)).2 : ∀ m,D.E m) k,hmem⟩ : D.U k)=D.i k x:=sEx hv1
  rw [hsub,hv2,← add_smul,sub_add_cancel,one_smul]
  exact (D.i (k+1) _).2
def Q53 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) :
  C(Z7 X j,Z9 D) :=
 XG j
  (fun n p=>⟨XA D n p,Q2e D n p⟩)
  (fun n=>cMk
   ((cK.add (cV.comp cS)).prodMk
    (((Zb n).comp
     ((cV.comp (Q3.comp
      (cK.mul (cK.sub (cV.comp cS))))).smul
      (cV.comp ((D.i n).continuous.comp cF)))).add
    ((Zb (n+1)).comp
     ((cV.comp (Q3.comp
      (cK.mul ((cV.comp cS).sub cK)))).smul
      (cV.comp ((D.i (n+1)).continuous.comp ((j n).continuous.comp
       ((D.H n).continuous.comp
        ((Q3.comp (cK.mul
         ((cV.comp cS).sub cK))).prodMk cF))))))))) _)
  (fun n x=>sEx (Q4m D n x))
def ZT {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (p : Z9 D) : Z7 X j :=
 if h0 : p.1.1≤ 7 / 8 then
  Qg j 0 (D.r 0 ⟨(p.1.2 : ∀ k,D.E k) 0,p.2.2.1 0 (by linarith [p.2.1]) (by push_cast;linarith)⟩) 0
 else
  let k:=Nat.floor p.1.1
  have hnn : 0≤ p.1.1:=by linarith
  if hk : p.1.1≤ (k : ℝ)+7 / 8 then
   Qg j k (D.r k ⟨(p.1.2 : ∀ m,D.E m) k,p.2.2.1 k (by linarith [Nat.floor_le hnn]) hk⟩) 0
  else
   Qg j (k+1) (D.r (k+1) ⟨(p.1.2 : ∀ m,D.E m) (k+1),
    p.2.2.1 (k+1) (by push_cast;linarith) (by push_cast;linarith [Nat.lt_floor_add_one p.1.1])⟩) 0
def X2 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (p : Z9 D) : Z7 X j :=
 open Classical in
 let τ : ℝ:=p.1.1 - (n : ℝ)
 if _h58 : τ≤ 5 / 8 then
  if hm : (p.1.2 : ∀ k,D.E k) n∈D.U n then
   Qg j n (D.r n ⟨(p.1.2 : ∀ k,D.E k) n,hm⟩) (Q0 (8 / 5*τ))
  else ZT D p
 else if _h34 : τ≤ 3 / 4 then
  if hm : (p.1.2 : ∀ k,D.E k) n∈D.U n then
   Qg j (n+1) (D.H (n+1) (Q0 (1 - 8*(τ - 5 / 8)),j n (D.r n ⟨(p.1.2 : ∀ k,D.E k) n,hm⟩))) 0
  else ZT D p
 else if _h78 : τ≤ 7 / 8 then
  if hm : (p.1.2 : ∀ k,D.E k) n∈D.U n then
   let s : uI:=Q0 (8*(τ - 3 / 4))
   if hseg : (1 - (s : ℝ))•(D.i (n+1) (j n (D.r n ⟨(p.1.2 : ∀ k,D.E k) n,hm⟩))).1 +
     (s : ℝ)•(p.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1) then
    Qg j (n+1) (D.r (n+1) ⟨_,hseg⟩) 0
   else Qg j (n+1) (j n (D.r n ⟨(p.1.2 : ∀ k,D.E k) n,hm⟩)) 0
  else ZT D p
 else
  if hm1 : (p.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1) then
   Qg j (n+1) (D.r (n+1) ⟨(p.1.2 : ∀ k,D.E k) (n+1),hm1⟩) 0
  else ZT D p
def Za {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (p : Z9 D) : Z7 X j :=
 if h0 : p.1.1≤ 0 then
  Qg j 0 (D.r 0 ⟨(p.1.2 : ∀ k,D.E k) 0,p.2.2.1 0 (by linarith [p.2.1]) (by linarith)⟩) 0
 else
  X2 D (Nat.floor p.1.1) p
lemma XS {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (p : Z9 D) (h1 : (n : ℝ)≤ p.1.1) (h2 : p.1.1≤ (n : ℝ)+1) :
  Za D p=X2 D n p:=by
 by_cases hp0 : p.1.1≤ 0
 ·have hn0 : n=0:=by
   have h : (n : ℝ)≤ 0:=by linarith
   have : n≤ 0:=by exact_mod_cast h
   omega
  subst hn0
  have hpeq : p.1.1=0:=le_antisymm hp0 (by simpa using h1)
  dsimp only [Za,X2]
  rw [dif_pos hp0,dif_pos (by linarith),dif_pos (p.2.2.1 0 (by linarith) (by linarith))]
  have hcl : Q0 (8 / 5*(p.1.1 - ((0 : ℕ) : ℝ)))=0:=Q4 (by rw [hpeq];norm_num)
  rw [hcl]
 ·push Not at hp0
  dsimp only [Za];rw [dif_neg (not_le.mpr hp0)]
  by_cases hlt : p.1.1< (n : ℝ)+1
  ·have hfl : Nat.floor p.1.1=n:=(Nat.floor_eq_iff (le_of_lt hp0)).mpr ⟨h1,hlt⟩
   rw [hfl]
  ·have hpeq : p.1.1=(n : ℝ)+1:=by linarith
   have hfl : Nat.floor p.1.1=n+1:=by rw [hpeq,← Nat.cast_succ,Nat.floor_natCast]
   rw [hfl]
   have hm1 : (p.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1) :=
    p.2.2.1 (n+1) (by push_cast;linarith) (by push_cast;linarith)
   dsimp only [X2]
   rw [dif_pos (by push_cast;linarith),dif_pos hm1,
    dif_neg (by linarith),dif_neg (by linarith),dif_neg (by linarith),dif_pos hm1]
   have hcl : Q0 (8 / 5*(p.1.1 - ((n+1 : ℕ) : ℝ)))=0 :=
    Q4 (by push_cast;linarith)
   rw [hcl]
lemma Q24 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) (n : ℕ) :
  ContinuousOn (X2 D n) { p : Z9 D | (n : ℝ) - 1 / 8< p.1.1∧p.1.1< (n : ℝ)+1+1 / 8 }:=by
 classical
 let W : Set (Z9 D):={ p | (n : ℝ) - 1 / 8< p.1.1∧p.1.1< (n : ℝ)+1+1 / 8 }
 rw [cDR,continuous_iff_isClosed]
 intro C hC
 let S1 : Set W:={ p | p.1.1.1≤ (n : ℝ)+7 / 8 }
 let S2 : Set W:={ p | (n : ℝ)+7 / 8≤ p.1.1.1 }
 have hS1 : IsClosed S1:=isClosed_le (cF.comp (cV.comp cV)) cK
 have hS2 : IsClosed S2:=isClosed_le continuous_const (cF.comp (cV.comp cV))
 have hsplit : (W.domRestrict (X2 D n)) ⁻¹' C =
   ((W.domRestrict (X2 D n)) ⁻¹' C∩S1)∪((W.domRestrict (X2 D n)) ⁻¹' C∩S2):=by
  ext p;simp only [Set.mem_union,sIn,sPe]
  exact ⟨fun hp=>(le_total p.1.1.1 ((n : ℝ)+7 / 8)).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
   fun h=>h.elim And.left And.left⟩
 rw [hsplit]
 refine IsClosed.union ?_ ?_
 ·have hm_n : ∀ p : S1,(p.1.1.1.2 : ∀ k,D.E k) n∈D.U n:=fun p =>
   p.1.1.2.2.1 n (by linarith [p.1.2.1]) p.2
  have hτ : Continuous (fun p : S1=>p.1.1.1.1 - (n : ℝ)) :=
   (cF.comp (cV.comp (cV.comp cV))).sub cK
  have hrn : Continuous (fun p : S1=>D.r n ⟨(p.1.1.1.2 : ∀ k,D.E k) n,hm_n p⟩) :=
   (D.r n).continuous.comp (((Qu n).comp
    (cS.comp (cV.comp (cV.comp cV)))).subtype_mk hm_n)
  let f1 : S1→ Z7 X j:=fun p=>Qg j n (D.r n ⟨(p.1.1.1.2 : ∀ k,D.E k) n,hm_n p⟩) (Q0 (8 / 5*(p.1.1.1.1 - (n : ℝ))))
  let f2 : S1→ Z7 X j:=fun p =>
   Qg j (n+1) (D.H (n+1) (Q0 (1 - 8*((p.1.1.1.1 - (n : ℝ)) - 5 / 8)),j n (D.r n ⟨(p.1.1.1.2 : ∀ k,D.E k) n,hm_n p⟩))) 0
  have hf1 : Continuous f1:=(Q6 j n).comp (hrn.prodMk (Q3.comp (cK.mul hτ)))
  have hf2 : Continuous f2:=(Q6 j (n+1)).comp
   ((((D.H (n+1)).continuous.comp
    ((Q3.comp (cK.sub (cK.mul (hτ.sub cK)))).prodMk
     ((j n).continuous.comp hrn)))).prodMk cK)
  let S1a : Set S1:={ p | p.1.1.1.1≤ (n : ℝ)+3 / 4 }
  let S1b : Set S1:={ p | (n : ℝ)+3 / 4≤ p.1.1.1.1 }
  have hS1a : IsClosed S1a:=isClosed_le (cF.comp (cV.comp (cV.comp cV))) cK
  have hS1b : IsClosed S1b:=isClosed_le continuous_const (cF.comp (cV.comp (cV.comp cV)))
  have hcS1 : Continuous (fun p : S1=>X2 D n p.1.1):=by
   rw [continuous_iff_isClosed]
   intro F hF
   have hsp : (fun p : S1=>X2 D n p.1.1) ⁻¹' F =
     ((fun p : S1=>X2 D n p.1.1) ⁻¹' F∩S1a)∪((fun p : S1=>X2 D n p.1.1) ⁻¹' F∩S1b):=by
    ext p;simp only [Set.mem_union,sIn,sPe]
    exact ⟨fun hp=>(le_total p.1.1.1.1 ((n : ℝ)+3 / 4)).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
     fun h=>h.elim And.left And.left⟩
   rw [hsp]
   refine IsClosed.union ?_ ?_
   ·have hg12 : Continuous (fun p : S1=>if p.1.1.1.1 - (n : ℝ)≤ 5 / 8 then f1 p else f2 p) :=
     Continuous.if_le hf1 hf2 hτ cK fun p hp=>by
      dsimp only [f1,f2]
      have hcl1 : Q0 (8 / 5*(p.1.1.1.1 - (n : ℝ)))=1:=Q2 (by linarith)
      have hcl2 : Q0 (1 - 8*((p.1.1.1.1 - (n : ℝ)) - 5 / 8))=1:=Q2 (by linarith)
      rw [hcl1,hcl2,(D.H (n+1)).apply_one,XK];rfl
    have hca : Continuous (fun p : S1a=>X2 D n p.1.1.1):=by
     have heq : (fun p : S1a=>X2 D n p.1.1.1) =
       fun p : S1a=>if p.1.1.1.1.1 - (n : ℝ)≤ 5 / 8 then f1 p.1 else f2 p.1:=by
      funext p
      dsimp only [X2,f1,f2]
      by_cases h58 : p.1.1.1.1.1 - (n : ℝ)≤ 5 / 8
      ·rw [dif_pos h58,if_pos h58,dif_pos (hm_n p.1)]
      ·have hp2 : p.1.1.1.1.1≤ (n : ℝ)+3 / 4:=p.2
       rw [dif_neg h58,if_neg h58,dif_pos (by linarith),dif_pos (hm_n p.1)]
     exact heq ▸ hg12.comp cV
    have himg:=hS1a.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hca)
    convert himg using 1
    ext p;simp only [sIn,sPe,sIm]
    exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
   ·have hseg_b : ∀ p : S1b,
      (1 - (Q0 (8*((p.1.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ)) •
       (D.i (n+1) (j n (D.r n ⟨(p.1.1.1.1.2 : ∀ k,D.E k) n,hm_n p.1⟩))).1 +
       (Q0 (8*((p.1.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ)•(p.1.1.1.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1) :=
     fun p=>p.1.1.1.2.2.2 n (by have : (n : ℝ)+3 / 4≤ p.1.1.1.1.1:=p.2;linarith) p.1.2 (hm_n p.1) _
    have hfb : Continuous (fun p : S1b =>
      Qg j (n+1) (D.r (n+1) ⟨_,hseg_b p⟩) 0) :=
     (Q6 j (n+1)).comp
      (((D.r (n+1)).continuous.comp (cMk
       (((cK.sub (cV.comp (Q3.comp
        (cK.mul ((hτ.comp cV).sub cK))))).smul
        (cV.comp ((D.i (n+1)).continuous.comp ((j n).continuous.comp (hrn.comp cV))))).add
        ((cV.comp (Q3.comp
         (cK.mul ((hτ.comp cV).sub cK)))).smul
         ((Qu (n+1)).comp (cS.comp
          (cV.comp (cV.comp (cV.comp cV))))))) hseg_b)).prodMk
       cK)
    have hcb : Continuous (fun p : S1b=>X2 D n p.1.1.1):=by
     have heq : (fun p : S1b=>X2 D n p.1.1.1) =
       fun p : S1b=>Qg j (n+1) (D.r (n+1) ⟨_,hseg_b p⟩) 0:=by
      funext p
      have hp2 : (n : ℝ)+3 / 4≤ p.1.1.1.1.1:=p.2
      have hp12 : p.1.1.1.1.1≤ (n : ℝ)+7 / 8:=p.1.2
      dsimp only [X2]
      rw [dif_neg (by linarith)]
      by_cases h34 : p.1.1.1.1.1 - (n : ℝ)≤ 3 / 4
      ·rw [dif_pos h34,dif_pos (hm_n p.1)]
       have hcl1 : Q0 (1 - 8*((p.1.1.1.1.1 - (n : ℝ)) - 5 / 8))=0 :=
        Q4 (by linarith)
       have hcl2 : Q0 (8*((p.1.1.1.1.1 - (n : ℝ)) - 3 / 4))=0 :=
        Q4 (by linarith)
       rw [hcl1,(D.H (n+1)).apply_zero]
       congr 1;change D.r (n+1) (D.i (n+1) _)=D.r (n+1) _
       apply cA (D.r (n+1));apply sEx
       change (D.i (n+1) _).1 =
        (1 - (Q0 (8*((p.1.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ))•(D.i (n+1) _).1 +
         (Q0 (8*((p.1.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ)•_
       rw [hcl2];change _=(1 - (0 : ℝ))•_+(0 : ℝ)•_;simp
      ·rw [dif_neg h34,dif_pos (by linarith),dif_pos (hm_n p.1),dif_pos (hseg_b p)]
     exact heq ▸ hfb
    have himg:=hS1b.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage hcb)
    convert himg using 1
    ext p;simp only [sIn,sPe,sIm]
    exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
  have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hcS1)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
 ·have hm1 : ∀ p : S2,(p.1.1.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1):=fun p =>
   p.1.1.2.2.1 (n+1) (by have : (n : ℝ)+7 / 8≤ p.1.1.1.1:=p.2;push_cast;linarith)
    (by have:=p.1.2.2;push_cast;linarith)
  have hf2 : Continuous (fun p : S2=>Qg j (n+1) (D.r (n+1) ⟨(p.1.1.1.2 : ∀ k,D.E k) (n+1),hm1 p⟩) 0) :=
   (Q6 j (n+1)).comp
    (((D.r (n+1)).continuous.comp (((Qu (n+1)).comp
     (cS.comp (cV.comp (cV.comp cV)))).subtype_mk hm1)).prodMk
     cK)
  have hcS2 : Continuous (fun p : S2=>X2 D n p.1.1):=by
   have heq : (fun p : S2=>X2 D n p.1.1) =
     fun p : S2=>Qg j (n+1) (D.r (n+1) ⟨(p.1.1.1.2 : ∀ k,D.E k) (n+1),hm1 p⟩) 0:=by
    funext p
    have hp2 : (n : ℝ)+7 / 8≤ p.1.1.1.1:=p.2
    dsimp only [X2]
    rw [dif_neg (by linarith),dif_neg (by linarith)]
    by_cases h78 : p.1.1.1.1 - (n : ℝ)≤ 7 / 8
    ·have heq78 : p.1.1.1.1 - (n : ℝ)=7 / 8:=by linarith
     have hmn : (p.1.1.1.2 : ∀ k,D.E k) n∈D.U n:=p.1.1.2.2.1 n (by linarith) (by linarith)
     have hseg:=p.1.1.2.2.2 n (by linarith) (by linarith) hmn
     rw [dif_pos h78,dif_pos hmn,dif_pos (hseg _)]
     congr 1;apply cA (D.r (n+1));apply sEx
     have hcl1 : Q0 (8*((p.1.1.1.1 - (n : ℝ)) - 3 / 4))=1 :=
      Q2 (by linarith)
     change (1 - (Q0 (8*((p.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ))•_ +
      (Q0 (8*((p.1.1.1.1 - (n : ℝ)) - 3 / 4)) : ℝ)•_=_
     rw [hcl1];change (1 - (1 : ℝ))•_+(1 : ℝ)•_=_;simp
    ·rw [dif_neg h78,dif_pos (hm1 p)]
   exact heq ▸ hf2
  have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hcS2)
  convert himg using 1
  ext p;simp only [sIn,sPe,sIm]
  exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
lemma Q37 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) :
  Continuous (Za D):=by
 rw [continuous_iff_continuousAt]
 intro p₀
 by_cases hneg : p₀.1.1< 0
 ·let W : Set (Z9 D):={ p | p.1.1< 0 }
  have hW_open : IsOpen W:=isOpen_lt (cF.comp cV) cK
  have hcont : ContinuousOn (Za D) W:=by
   rw [cDR]
   have hm0 : ∀ p : W,(p.1.1.2 : ∀ k,D.E k) 0∈D.U 0:=fun p =>
    p.1.2.2.1 0 (by linarith [p.1.2.1]) (by have:=p.2;change p.1.1.1< 0 at this;linarith)
   have hf : Continuous (fun p : W=>Qg j 0 (D.r 0 ⟨(p.1.1.2 : ∀ k,D.E k) 0,hm0 p⟩) 0) :=
    (Q6 j 0).comp
     (((D.r 0).continuous.comp (((Qu 0).comp
      (cS.comp (cV.comp cV))).subtype_mk hm0)).prodMk
      cK)
   have heq : W.domRestrict (Za D)=fun p : W=>Qg j 0 (D.r 0 ⟨(p.1.1.2 : ∀ k,D.E k) 0,hm0 p⟩) 0:=by
    funext p;dsimp only [Set.domRestrict,Za];rw [dif_pos (le_of_lt p.2)]
   exact heq ▸ hf
  exact hcont.continuousAt (hW_open.mem_nhds hneg)
 ·push Not at hneg
  by_cases hzero : p₀.1.1=0
  ·let W : Set (Z9 D):={ p | p.1.1< 1 / 2 }
   have hW_open : IsOpen W:=isOpen_lt (cF.comp cV) cK
   have hp₀W : p₀∈W:=by change p₀.1.1< 1 / 2;linarith
   have hcont : ContinuousOn (Za D) W:=by
    rw [cDR]
    have hm0 : ∀ p : W,(p.1.1.2 : ∀ k,D.E k) 0∈D.U 0:=fun p =>
     p.1.2.2.1 0 (by linarith [p.1.2.1]) (by have:=p.2;change p.1.1.1< 1 / 2 at this;linarith)
    have hf : Continuous (fun p : W=>Qg j 0 (D.r 0 ⟨(p.1.1.2 : ∀ k,D.E k) 0,hm0 p⟩) (Q0 (8 / 5*p.1.1.1))) :=
     (Q6 j 0).comp
      (((D.r 0).continuous.comp (((Qu 0).comp
       (cS.comp (cV.comp cV))).subtype_mk hm0)).prodMk
       (Q3.comp (cK.mul (cF.comp (cV.comp cV)))))
    have heq : W.domRestrict (Za D)=fun p : W =>
      Qg j 0 (D.r 0 ⟨(p.1.1.2 : ∀ k,D.E k) 0,hm0 p⟩) (Q0 (8 / 5*p.1.1.1)):=by
     funext p
     have hlt : p.1.1.1< 1 / 2:=p.2
     by_cases hle0 : p.1.1.1≤ 0
     ·dsimp only [Set.domRestrict,Za];rw [dif_pos hle0]
      have hcl : Q0 (8 / 5*p.1.1.1)=0:=Q4 (by linarith)
      rw [hcl]
     ·push Not at hle0
      have h1:=XS D 0 p.1 (by simpa using le_of_lt hle0) (by push_cast;linarith)
      change Za D p.1=_
      rw [h1];dsimp only [X2]
      rw [dif_pos (by push_cast;linarith),dif_pos (hm0 p)]
      congr 1;apply cA Q0;push_cast;ring
    exact heq ▸ hf
   exact hcont.continuousAt (hW_open.mem_nhds hp₀W)
  ·have hpos : 0< p₀.1.1:=lt_of_le_of_ne hneg (Ne.symm hzero)
   by_cases hint : (Nat.floor p₀.1.1 : ℝ)< p₀.1.1
   ·let n:=Nat.floor p₀.1.1
    let W : Set (Z9 D):={ p | (n : ℝ)< p.1.1∧p.1.1< (n : ℝ)+1 }
    have hW_open : IsOpen W :=
     (isOpen_lt continuous_const (cF.comp cV)).inter
      (isOpen_lt (cF.comp cV) cK)
    have hp₀W : p₀∈W:=⟨hint,Nat.lt_floor_add_one p₀.1.1⟩
    have hsub : W⊆{ p : Z9 D | (n : ℝ) - 1 / 8< p.1.1∧p.1.1< (n : ℝ)+1+1 / 8 } :=
     fun p hp=>⟨by linarith [hp.1],by linarith [hp.2]⟩
    have hcont_cell:=(Q24 D n).mono hsub
    exact (hcont_cell.continuousAt (hW_open.mem_nhds hp₀W)).congr
     (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀W) fun p hp =>
      (XS D n p (le_of_lt hp.1) (le_of_lt hp.2)).symm)
   ·have hfl_eq : p₀.1.1=(Nat.floor p₀.1.1 : ℝ):=le_antisymm (not_lt.mp hint) (Nat.floor_le hneg)
    have hfl_pos : 0< Nat.floor p₀.1.1:=by
     by_contra hle;push Not at hle
     have hfz : Nat.floor p₀.1.1=0:=Nat.le_zero.mp hle
     rw [hfz,Nat.cast_zero] at hfl_eq;linarith
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfl_pos)
    have hp₀_val : p₀.1.1=(n : ℝ)+1:=by rw [hfl_eq,hn,Nat.cast_succ]
    let W : Set (Z9 D):={ p | (n : ℝ)+7 / 8< p.1.1∧p.1.1< (n : ℝ)+1+1 / 2 }
    have hW_open : IsOpen W :=
     (isOpen_lt continuous_const (cF.comp cV)).inter
      (isOpen_lt (cF.comp cV) cK)
    have hp₀W : p₀∈W:=⟨by linarith,by linarith⟩
    have hcont : ContinuousOn (Za D) W:=by
     rw [cDR]
     have hm1 : ∀ p : W,(p.1.1.2 : ∀ k,D.E k) (n+1)∈D.U (n+1):=fun p =>
      p.1.2.2.1 (n+1) (by push_cast;linarith [p.2.1]) (by push_cast;linarith [p.2.2])
     have hf : Continuous (fun p : W =>
       Qg j (n+1) (D.r (n+1) ⟨(p.1.1.2 : ∀ k,D.E k) (n+1),hm1 p⟩)
        (Q0 (8 / 5*(p.1.1.1 - ((n+1 : ℕ) : ℝ))))) :=
      (Q6 j (n+1)).comp
       (((D.r (n+1)).continuous.comp (((Qu (n+1)).comp
        (cS.comp (cV.comp cV))).subtype_mk hm1)).prodMk
        (Q3.comp (cK.mul
         ((cF.comp (cV.comp cV)).sub cK))))
     have heq : W.domRestrict (Za D)=fun p : W =>
       Qg j (n+1) (D.r (n+1) ⟨(p.1.1.2 : ∀ k,D.E k) (n+1),hm1 p⟩)
        (Q0 (8 / 5*(p.1.1.1 - ((n+1 : ℕ) : ℝ)))):=by
      funext p
      change Za D p.1=_
      by_cases hle : p.1.1.1≤ (n : ℝ)+1
      ·rw [XS D n p.1 (by linarith [p.2.1]) hle]
       dsimp only [X2]
       rw [dif_neg (by linarith [p.2.1]),dif_neg (by linarith [p.2.1]),
        dif_neg (by linarith [p.2.1]),dif_pos (hm1 p)]
       have hcl : Q0 (8 / 5*(p.1.1.1 - ((n+1 : ℕ) : ℝ)))=0 :=
        Q4 (by push_cast;linarith)
       rw [hcl]
      ·push_cast at hle ⊢
       rw [XS D (n+1) p.1 (by push_cast;linarith) (by push_cast;linarith [p.2.2])]
       dsimp only [X2]
       rw [dif_pos (by push_cast;linarith [p.2.2]),dif_pos (hm1 p)]
       congr 1;apply cA Q0;push_cast;ring
     exact heq ▸ hf
    exact hcont.continuousAt (hW_open.mem_nhds hp₀W)
def Q51 {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) :
  C(Z9 D,Z7 X j) :=
 ⟨Za D,Q37 D⟩
lemma Q4p {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j)
  (n : ℕ) (x : X n) (τ : uI) :
  Q51 D (Q53 D (Qg j n x τ)) =
   if (τ : ℝ)≤ 5 / 8 then
    Qg j n (D.H n (0,x)) (Q0 (8 / 5*(τ : ℝ)))
   else if (τ : ℝ)≤ 3 / 4 then
    Qg j (n+1) (D.H (n+1) (Q0 (1 - 8*((τ : ℝ) - 5 / 8)),j n (D.H n (0,x)))) 0
   else if (τ : ℝ)≤ 7 / 8 then
    Qg j (n+1) (D.H (n+1) (0,j n (D.H n (0,x)))) 0
   else
    Qg j (n+1) (D.H (n+1) (0,j n (D.H n (Q0 (8*((τ : ℝ) - 7 / 8)),x)))) 0:=by
 classical
 change Za D ⟨XA D n (x,τ),Q2e D n (x,τ)⟩=_
 rw [XS D n ⟨XA D n (x,τ),Q2e D n (x,τ)⟩
  (by change (n : ℝ)≤ (n : ℝ)+(τ : ℝ);linarith [τ.2.1])
  (by change (n : ℝ)+(τ : ℝ)≤ (n : ℝ)+1;linarith [τ.2.2])]
 have hsub_eq : (XA D n (x,τ)).1 - (n : ℝ)=(τ : ℝ):=by
  change (n : ℝ)+(τ : ℝ) - (n : ℝ)=(τ : ℝ);ring
 dsimp only [X2]
 rw [hsub_eq]
 by_cases h58 : (τ : ℝ)≤ 5 / 8
 ·rw [dif_pos h58,if_pos h58]
  have ha : Q0 (8*(1 - (τ : ℝ)))=1:=Q2 (by linarith)
  have hvn : ((XA D n (x,τ)).2 : ∀ m,D.E m) n=(D.i n x).1:=by
   rw [Z3,ha];change (1 : ℝ)•_=_;rw [one_smul]
  have hm : ((XA D n (x,τ)).2 : ∀ m,D.E m) n∈D.U n:=by rw [hvn];exact (D.i n x).2
  rw [dif_pos hm]
  congr 1;rw [(D.H n).apply_zero]
  change D.r n ⟨_,hm⟩=D.r n (D.i n x)
  exact cA (D.r n) (sEx hvn)
 ·rw [dif_neg h58,if_neg h58]
  by_cases h34 : (τ : ℝ)≤ 3 / 4
  ·rw [dif_pos h34,if_pos h34]
   have ha : Q0 (8*(1 - (τ : ℝ)))=1:=Q2 (by linarith)
   have hvn : ((XA D n (x,τ)).2 : ∀ m,D.E m) n=(D.i n x).1:=by
    rw [Z3,ha];change (1 : ℝ)•_=_;rw [one_smul]
   have hm : ((XA D n (x,τ)).2 : ∀ m,D.E m) n∈D.U n:=by rw [hvn];exact (D.i n x).2
   rw [dif_pos hm]
   congr 1;apply cA (D.H (n+1));refine Prod.ext rfl ?_
   rw [(D.H n).apply_zero]
   exact cA (j n) (cA (D.r n) (sEx hvn))
  ·rw [dif_neg h34,if_neg h34]
   by_cases h78 : (τ : ℝ)≤ 7 / 8
   ·rw [dif_pos h78,if_pos h78]
    have ha : Q0 (8*(1 - (τ : ℝ)))=1:=Q2 (by linarith)
    have hb : Q0 (8*((τ : ℝ) - 1 / 2))=1:=Q2 (by linarith)
    have hc : Q0 (8*((τ : ℝ) - 7 / 8))=0:=Q4 (by linarith)
    have hvn : ((XA D n (x,τ)).2 : ∀ m,D.E m) n=(D.i n x).1:=by
     rw [Z3,ha];change (1 : ℝ)•_=_;rw [one_smul]
    have hvn1 : ((XA D n (x,τ)).2 : ∀ m,D.E m) (n+1)=(D.i (n+1) (j n (D.H n (0,x)))).1:=by
     rw [Zv,hb,hc];change (1 : ℝ)•_=_;rw [one_smul]
    have hm : ((XA D n (x,τ)).2 : ∀ m,D.E m) n∈D.U n:=by rw [hvn];exact (D.i n x).2
    have hr_eq : D.r n ⟨_,hm⟩=D.H n (0,x):=by
     rw [(D.H n).apply_zero];exact cA (D.r n) (sEx hvn)
    have hseg_eq : ∀ s : uI,
      (1 - (s : ℝ))•(D.i (n+1) (j n (D.r n ⟨_,hm⟩))).1 +
       (s : ℝ)•((XA D n (x,τ)).2 : ∀ m,D.E m) (n+1) =
      (D.i (n+1) (j n (D.H n (0,x)))).1:=fun s=>by
     rw [hr_eq,hvn1,← add_smul,sub_add_cancel,one_smul]
    rw [dif_pos hm,dif_pos (by rw [hseg_eq];exact (D.i (n+1) _).2)]
    congr 1;rw [(D.H (n+1)).apply_zero]
    exact cA (D.r (n+1)) (sEx (hseg_eq _))
   ·rw [dif_neg h78,if_neg h78]
    have hb : Q0 (8*((τ : ℝ) - 1 / 2))=1:=Q2 (by linarith)
    have hvn1 : ((XA D n (x,τ)).2 : ∀ m,D.E m) (n+1) =
      (D.i (n+1) (j n (D.H n (Q0 (8*((τ : ℝ) - 7 / 8)),x)))).1:=by
     rw [Zv,hb];change (1 : ℝ)•_=_;rw [one_smul]
    have hm1 : ((XA D n (x,τ)).2 : ∀ m,D.E m) (n+1)∈D.U (n+1):=by
     rw [hvn1];exact (D.i (n+1) _).2
    rw [dif_pos hm1]
    congr 1;rw [(D.H (n+1)).apply_zero]
    exact cA (D.r (n+1)) (sEx hvn1)
lemma Q4r {X : ℕ→ Type u} [∀ n,tSp (X n)]
  {j : ∀ n,C(X n,X (n+1))} (D : SeqOpenData X j) :
  Nonempty (cH ((Q51 D).comp (Q53 D)) (cId (Z7 X j))):=by
 let FA (n : ℕ) (q : uI×(X n×uI)) : Z7 X j :=
  let u:=q.1;let x:=q.2.1;let τ:=q.2.2
  if (τ : ℝ)≤ 5 / 8 then
   Qg j n (D.H n (u,x)) (Q0 (8 / 5*(τ : ℝ)))
  else if (τ : ℝ)≤ 3 / 4 then
   Qg j (n+1) (D.H (n+1) (Q0 ((u : ℝ)+(1 - (u : ℝ))*(1 - 8*((τ : ℝ) - 5 / 8))),
    j n (D.H n (u,x)))) 0
  else if (τ : ℝ)≤ 7 / 8 then
   Qg j (n+1) (D.H (n+1) (u,j n (D.H n (u,x)))) 0
  else
   Qg j (n+1) (D.H (n+1) (u,
    j n (D.H n (Q0 ((u : ℝ)+(1 - (u : ℝ))*8*((τ : ℝ) - 7 / 8)),x)))) 0
 have hFA_cont : ∀ n,Continuous (FA n):=fun n=>by
  have hu : Continuous (fun q : uI×(X n×uI)=>q.1):=cF
  have hx : Continuous (fun q : uI×(X n×uI)=>q.2.1):=cF.comp cS
  have hτ : Continuous (fun q : uI×(X n×uI)=>(q.2.2 : ℝ)) :=
   cV.comp (cS.comp cS)
  have hHux : Continuous (fun q : uI×(X n×uI)=>D.H n (q.1,q.2.1)) :=
   (D.H n).continuous.comp (hu.prodMk hx)
  have hf1 : Continuous (fun q : uI×(X n×uI) =>
    Qg j n (D.H n (q.1,q.2.1)) (Q0 (8 / 5*(q.2.2 : ℝ)))) :=
   (Q6 j n).comp (hHux.prodMk (Q3.comp (cK.mul hτ)))
  have hf2 : Continuous (fun q : uI×(X n×uI) =>
    Qg j (n+1) (D.H (n+1) (Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*(1 - 8*((q.2.2 : ℝ) - 5 / 8))),
     j n (D.H n (q.1,q.2.1)))) 0) :=
   (Q6 j (n+1)).comp
    (((D.H (n+1)).continuous.comp
     ((Q3.comp
      ((cV.comp hu).add
       ((cK.sub (cV.comp hu)).mul
        (cK.sub (cK.mul (hτ.sub cK)))))).prodMk
      ((j n).continuous.comp hHux))).prodMk cK)
  have hf3 : Continuous (fun q : uI×(X n×uI) =>
    Qg j (n+1) (D.H (n+1) (q.1,j n (D.H n (q.1,q.2.1)))) 0) :=
   (Q6 j (n+1)).comp
    (((D.H (n+1)).continuous.comp (hu.prodMk ((j n).continuous.comp hHux))).prodMk cK)
  have hf4 : Continuous (fun q : uI×(X n×uI) =>
    Qg j (n+1) (D.H (n+1) (q.1,
     j n (D.H n (Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*8*((q.2.2 : ℝ) - 7 / 8)),q.2.1)))) 0) :=
   (Q6 j (n+1)).comp
    (((D.H (n+1)).continuous.comp (hu.prodMk ((j n).continuous.comp
     ((D.H n).continuous.comp
      ((Q3.comp
       ((cV.comp hu).add
        (((cK.sub (cV.comp hu)).mul cK).mul
         (hτ.sub cK)))).prodMk hx))))).prodMk cK)
  have hg34 : Continuous (fun q : uI×(X n×uI) =>
    if (q.2.2 : ℝ)≤ 7 / 8 then
     Qg j (n+1) (D.H (n+1) (q.1,j n (D.H n (q.1,q.2.1)))) 0
    else
     Qg j (n+1) (D.H (n+1) (q.1,
      j n (D.H n (Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*8*((q.2.2 : ℝ) - 7 / 8)),q.2.1)))) 0) :=
   Continuous.if_le hf3 hf4 hτ cK fun q hq=>by
    have hcl : Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*8*((q.2.2 : ℝ) - 7 / 8))=q.1:=by
     apply sEx
     have heq : (q.1 : ℝ)+(1 - (q.1 : ℝ))*8*((q.2.2 : ℝ) - 7 / 8)=(q.1 : ℝ):=by rw [hq];ring
     rw [heq,Qd q.1.2.1 q.1.2.2]
    rw [hcl]
  have hg234 : Continuous (fun q : uI×(X n×uI) =>
    if (q.2.2 : ℝ)≤ 3 / 4 then
     Qg j (n+1) (D.H (n+1) (Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*(1 - 8*((q.2.2 : ℝ) - 5 / 8))),
      j n (D.H n (q.1,q.2.1)))) 0
    else if (q.2.2 : ℝ)≤ 7 / 8 then
     Qg j (n+1) (D.H (n+1) (q.1,j n (D.H n (q.1,q.2.1)))) 0
    else
     Qg j (n+1) (D.H (n+1) (q.1,
      j n (D.H n (Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*8*((q.2.2 : ℝ) - 7 / 8)),q.2.1)))) 0) :=
   Continuous.if_le hf2 hg34 hτ cK fun q hq=>by
    rw [if_pos (by linarith)]
    have hcl : Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*(1 - 8*((q.2.2 : ℝ) - 5 / 8)))=q.1:=by
     apply sEx
     have heq : (q.1 : ℝ)+(1 - (q.1 : ℝ))*(1 - 8*((q.2.2 : ℝ) - 5 / 8))=(q.1 : ℝ):=by rw [hq];ring
     rw [heq,Qd q.1.2.1 q.1.2.2]
    rw [hcl]
  exact Continuous.if_le hf1 hg234 hτ cK fun q hq=>by
   rw [if_pos (by linarith)]
   have hcl1 : Q0 (8 / 5*(q.2.2 : ℝ))=1:=Q2 (by linarith)
   have hcl2 : Q0 ((q.1 : ℝ)+(1 - (q.1 : ℝ))*(1 - 8*((q.2.2 : ℝ) - 5 / 8)))=1 :=
    Q2 (by rw [hq];linarith)
   rw [hcl1,hcl2,(D.H (n+1)).apply_one,XK];rfl
 have hFA_glue : ∀ n u x,FA n (u,x,1)=FA (n+1) (u,j n x,0):=fun n u x=>by
  dsimp only [FA]
  rw [if_neg (by change ¬ (1 : ℝ)≤ 5 / 8;norm_num),
   if_neg (by change ¬ (1 : ℝ)≤ 3 / 4;norm_num),
   if_neg (by change ¬ (1 : ℝ)≤ 7 / 8;norm_num),
   if_pos (by change (0 : ℝ)≤ 5 / 8;norm_num)]
  have hcl1 : Q0 ((u : ℝ)+(1 - (u : ℝ))*8*(((1 : uI) : ℝ) - 7 / 8))=1 :=
   Q2 (by change (1 : ℝ)≤ (u : ℝ)+(1 - (u : ℝ))*8*((1 : ℝ) - 7 / 8);linarith)
  have hcl0 : Q0 (8 / 5*((0 : uI) : ℝ))=0 :=
   Q4 (by change 8 / 5*(0 : ℝ)≤ 0;norm_num)
  rw [hcl1,hcl0,(D.H n).apply_one];rfl
 let midMap : C(Z7 X j,Z7 X j) :=
  XG j
   (fun n p=>Qg j n p.1 (Q0 (8 / 5*(p.2 : ℝ))))
   (fun n=>(Q6 j n).comp
    (cF.prodMk (Q3.comp (cK.mul (cV.comp cS)))))
   (fun n x=>by
    have h1 : Q0 (8 / 5*((1 : uI) : ℝ))=1 :=
     Q2 (by change (1 : ℝ)≤ 8 / 5*1;norm_num)
    have h0 : Q0 (8 / 5*((0 : uI) : ℝ))=0 :=
     Q4 (by change 8 / 5*0≤ 0;norm_num)
    rw [h1,h0,XK])
 let HA : cH ((Q51 D).comp (Q53 D)) midMap :=
  {toFun:=QX j FA hFA_glue
   continuous_toFun:=QB j FA hFA_cont hFA_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨n,x,τ⟩=>by
    change FA n (0,x,τ)=Q51 D (Q53 D (Qg j n x τ))
    rw [Q4p]
    dsimp only [FA]
    by_cases h58 : (τ : ℝ)≤ 5 / 8
    ·rw [if_pos h58,if_pos h58]
    ·rw [if_neg h58,if_neg h58]
     by_cases h34 : (τ : ℝ)≤ 3 / 4
     ·rw [if_pos h34,if_pos h34]
      congr 1;apply cA (D.H (n+1));refine Prod.ext (cA Q0 ?_) rfl
      change (0 : ℝ)+(1 - 0)*(1 - 8*((τ : ℝ) - 5 / 8))=1 - 8*((τ : ℝ) - 5 / 8);ring
     ·rw [if_neg h34,if_neg h34]
      by_cases h78 : (τ : ℝ)≤ 7 / 8
      ·rw [if_pos h78,if_pos h78]
      ·rw [if_neg h78,if_neg h78]
       congr 1;apply cA (D.H (n+1));refine Prod.ext rfl ?_
       apply cA (j n);apply cA (D.H n);refine Prod.ext (cA Q0 ?_) rfl
       change (0 : ℝ)+(1 - 0)*8*((τ : ℝ) - 7 / 8)=8*((τ : ℝ) - 7 / 8);ring
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨n,x,τ⟩=>by
    change FA n (1,x,τ)=Qg j n x (Q0 (8 / 5*(τ : ℝ)))
    dsimp only [FA]
    by_cases h58 : (τ : ℝ)≤ 5 / 8
    ·rw [if_pos h58,(D.H n).apply_one];rfl
    ·rw [if_neg h58]
     have hcl_out : Q0 (8 / 5*(τ : ℝ))=1:=Q2 (by linarith)
     rw [hcl_out,XK]
     by_cases h34 : (τ : ℝ)≤ 3 / 4
     ·rw [if_pos h34]
      have hcl : Q0 (((1 : uI) : ℝ)+(1 - ((1 : uI) : ℝ))*(1 - 8*((τ : ℝ) - 5 / 8)))=1 :=
       Q2 (by change (1 : ℝ)≤ 1+(1 - 1)*(1 - 8*((τ : ℝ) - 5 / 8));linarith)
      rw [hcl,(D.H n).apply_one,(D.H (n+1)).apply_one];rfl
     ·rw [if_neg h34]
      by_cases h78 : (τ : ℝ)≤ 7 / 8
      ·rw [if_pos h78,(D.H n).apply_one,(D.H (n+1)).apply_one];rfl
      ·rw [if_neg h78]
       have hcl : Q0 (((1 : uI) : ℝ)+(1 - ((1 : uI) : ℝ))*8*((τ : ℝ) - 7 / 8))=1 :=
        Q2 (by change (1 : ℝ)≤ 1+(1 - 1)*8*((τ : ℝ) - 7 / 8);linarith)
       rw [hcl,(D.H n).apply_one,(D.H (n+1)).apply_one];rfl }
 let FB (n : ℕ) (q : uI×(X n×uI)) : Z7 X j :=
  let u:=q.1;let x:=q.2.1;let τ:=q.2.2
  Qg j n x ⟨(1 - (u : ℝ))*(Q0 (8 / 5*(τ : ℝ)) : ℝ)+(u : ℝ)*(τ : ℝ),
   add_nonneg (mul_nonneg (by linarith [u.2.2]) (Q0 _).2.1) (mul_nonneg u.2.1 τ.2.1),
   by nlinarith [u.2.1,u.2.2,(Q0 (8 / 5*(τ : ℝ))).2.2,τ.2.2]⟩
 have hFB_cont : ∀ n,Continuous (FB n):=fun n =>
  (Q6 j n).comp
   ((cF.comp cS).prodMk
    (cMk
     (((cK.sub (cV.comp cF)).mul
      (cV.comp (Q3.comp
       (cK.mul (cV.comp (cS.comp cS)))))).add
      ((cV.comp cF).mul
       (cV.comp (cS.comp cS)))) _))
 have hFB_glue : ∀ n u x,FB n (u,x,1)=FB (n+1) (u,j n x,0):=fun n u x=>by
  dsimp only [FB]
  have h1 : (⟨(1 - (u : ℝ))*(Q0 (8 / 5*((1 : uI) : ℝ)) : ℝ) +
    (u : ℝ)*((1 : uI) : ℝ),
    add_nonneg (mul_nonneg (by linarith [u.2.2]) (Q0 _).2.1) (mul_nonneg u.2.1 (1 : uI).2.1),
    by nlinarith [u.2.1,u.2.2,(Q0 (8 / 5*((1 : uI) : ℝ))).2.2,(1 : uI).2.2]⟩ : uI)=1:=by
   apply sEx
   have hcl : Q0 (8 / 5*((1 : uI) : ℝ))=1 :=
    Q2 (by change (1 : ℝ)≤ 8 / 5*1;norm_num)
   change (1 - (u : ℝ))*(Q0 (8 / 5*((1 : uI) : ℝ)) : ℝ)+(u : ℝ)*((1 : uI) : ℝ)=1
   rw [hcl];change (1 - (u : ℝ))*(1 : ℝ)+(u : ℝ)*1=1;ring
  have h0 : (⟨(1 - (u : ℝ))*(Q0 (8 / 5*((0 : uI) : ℝ)) : ℝ) +
    (u : ℝ)*((0 : uI) : ℝ),
    add_nonneg (mul_nonneg (by linarith [u.2.2]) (Q0 _).2.1) (mul_nonneg u.2.1 (0 : uI).2.1),
    by nlinarith [u.2.1,u.2.2,(Q0 (8 / 5*((0 : uI) : ℝ))).2.2,(0 : uI).2.2]⟩ : uI)=0:=by
   apply sEx
   have hcl : Q0 (8 / 5*((0 : uI) : ℝ))=0 :=
    Q4 (by change 8 / 5*0≤ 0;norm_num)
   change (1 - (u : ℝ))*(Q0 (8 / 5*((0 : uI) : ℝ)) : ℝ)+(u : ℝ)*((0 : uI) : ℝ)=0
   rw [hcl];change (1 - (u : ℝ))*(0 : ℝ)+(u : ℝ)*0=0;ring
  exact (cA (Qg j n x) h1).trans ((XK j n x).trans (cA (Qg j (n+1) (j n x)) h0.symm))
 let HB : cH midMap (cId (Z7 X j)) :=
  {toFun:=QX j FB hFB_glue
   continuous_toFun:=QB j FB hFB_cont hFB_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨n,x,τ⟩=>by
    change FB n (0,x,τ)=Qg j n x (Q0 (8 / 5*(τ : ℝ)))
    dsimp only [FB];congr 1;apply sEx
    change (1 - (0 : ℝ))*(Q0 (8 / 5*(τ : ℝ)) : ℝ)+0*(τ : ℝ)=_;ring
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨n,x,τ⟩=>by
    change FB n (1,x,τ)=Qg j n x τ
    dsimp only [FB];congr 1;apply sEx
    change (1 - (1 : ℝ))*(Q0 (8 / 5*(τ : ℝ)) : ℝ)+1*(τ : ℝ)=(τ : ℝ);ring }
 exact ⟨HA.trans HB⟩
theorem Q3t {X : ℕ→ Type u} [∀ n,tSp (X n)]
  (j : ∀ n,C(X n,X (n+1))) (hX : ∀ n,XH (X n)) :
  XH (Z7 X j):=by
 classical
 let D : SeqOpenData X j:={
  E:=fun n=>(hX n).choose
  hNE:=fun n=>(hX n).choose_spec.choose
  hSE:=fun n=>(hX n).choose_spec.choose_spec.choose
  U:=fun n=>(hX n).choose_spec.choose_spec.choose_spec.choose
  hU:=fun n=>(hX n).choose_spec.choose_spec.choose_spec.choose_spec.1
  i:=fun n=>(hX n).choose_spec.choose_spec.choose_spec.choose_spec.2.choose
  r:=fun n=>(hX n).choose_spec.choose_spec.choose_spec.choose_spec.2.choose_spec.choose
  H:=fun n=>(hX n).choose_spec.choose_spec.choose_spec.choose_spec.2.choose_spec.choose_spec.some
 }
 let _ : ∀ n,NormedAddCommGroup (D.E n):=D.hNE
 let _ : ∀ n,NormedSpace ℝ (D.E n):=D.hSE
 exact ⟨Q2a D,inferInstance,inferInstance,Z9 D,Q45 D,
  Q53 D,Q51 D,Q4r D⟩
theorem Q3z (K : Type u) [tSp K] [T2Space K]
  [Topology.CWComplex (sU : Set K)] :
  XH K :=
 Zw (Q1n (K:=K))
  (Q3t (Qh K) (fun n=>Q48 n))
theorem Zl {X : Type u} [tSp X]
  (hX : OMA.S_mo_415439.HasCWType X) :
  XH X:=by
 rcases hX with ⟨K,_,⟨_⟩,⟨e⟩⟩
 exact Zw e (Q3z K)
end
section
def Xm (k : ℕ) (x : Fin k→ ℝ) : Fin (k+1)→ ℝ :=
 Fin.snoc (fun i : Fin k=>x i+((k+1 : ℕ) : ℝ)⁻¹)
  (((k+1 : ℕ) : ℝ)⁻¹ - ∑ i : Fin k,x i)
def Q0x (k : ℕ) (u : Fin (k+1)→ ℝ) : Fin k→ ℝ :=
 fun i=>u i.castSucc - ((k+1 : ℕ) : ℝ)⁻¹
lemma Q4l (k : ℕ) (x : Fin k→ ℝ) :
  ∑ i : Fin (k+1),Xm k x i=1:=by
 rw [Fin.sum_univ_castSucc]
 simp only [Xm,Fin.snoc_castSucc,Fin.snoc_last]
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hpos : ((k+1 : ℕ) : ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
 push_cast at hpos ⊢
 field_simp [hpos];ring
lemma Q3h (k : ℕ) (x : Fin k→ ℝ) :
  Q0x k (Xm k x)=x:=by
 ext i
 simp only [Q0x,Xm,Fin.snoc_castSucc]
 ring
lemma Q16 (k : ℕ) (u : Fin (k+1)→ ℝ) (hsum : ∑ i : Fin (k+1),u i=1) :
  Xm k (Q0x k u)=u:=by
 ext j
 refine Fin.lastCases ?_ (fun i=>?_) j
 ·simp only [Xm,Q0x,Fin.snoc_last]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_castSucc] at hsum
  have hpos : ((k+1 : ℕ) : ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast at hpos ⊢
  have h1 : ((k : ℝ)+1)*((k : ℝ)+1)⁻¹=1:=mul_inv_cancel₀ hpos
  linarith
 ·simp only [Xm,Q0x,Fin.snoc_castSucc];ring
lemma Q2k (k : ℕ) : Continuous (Xm k):=by
 refine continuous_pi fun j=>Fin.lastCases ?_ (fun i=>?_) j
 ·simp only [Xm,Fin.snoc_last]
  exact cK.sub (continuous_finsetSum _ fun i _=>continuous_apply i)
 ·simp only [Xm,Fin.snoc_castSucc]
  exact (continuous_apply i).add cK
lemma Q2o (k : ℕ) : Continuous (Q0x k) :=
 continuous_pi fun i=>(continuous_apply i.castSucc).sub cK
def Qs (n : ℕ) (x : Fin (n+1)→ ℝ) : ℝ :=
 ((n+2 : ℕ) : ℝ)*max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i))
  (∑ i : Fin (n+1),x i)
lemma continuous_finset_sup' {ι X : Type*} [tSp X]
  (s : Finset ι) (hs : s.Nonempty) (f : ι→ X→ ℝ) (hf : ∀ i∈s,Continuous (f i)) :
  Continuous (fun x=>s.sup' hs (fun i=>f i x)):=by
 induction hs using Finset.Nonempty.cons_induction with
 | singleton a =>
  simpa using hf a (Finset.mem_singleton_self a)
 | cons a t ha ht ih =>
  have h1 : Continuous (f a):=hf a (Finset.mem_cons_self a t)
  have h2 : Continuous (fun x=>t.sup' ht (fun i=>f i x)) :=
   ih fun i hi=>hf i (Finset.mem_cons_of_mem hi)
  have heq : (fun x=>(Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i=>f i x)) =
    fun x=>max (f a x) (t.sup' ht (fun i=>f i x)) :=
   funext fun x=>Finset.sup'_cons ht (fun i=>f i x)
  exact heq ▸ h1.max h2
lemma Q0j (n : ℕ) : Continuous (Qs n) :=
 cK.mul
  ((continuous_finset_sup' Finset.univ Finset.univ_nonempty (fun i (x : Fin (n+1)→ ℝ)=>-x i)
   fun i _=>(continuous_apply i).neg).max (continuous_finsetSum _ fun i _=>continuous_apply i))
lemma ZC (n : ℕ) (x : Fin (n+1)→ ℝ) : 0≤ Qs n x:=by
 refine mul_nonneg (Nat.cast_nonneg _) ?_
 by_cases hneg : ∃ i : Fin (n+1),0≤ -x i
 ·rcases hneg with ⟨i,hi⟩
  exact le_trans hi (le_trans (Finset.le_sup' (fun j=>-x j) (fMU i)) (le_max_left _ _))
 ·push Not at hneg
  have hsum : 0≤ ∑ i : Fin (n+1),x i:=Finset.sum_nonneg fun i _=>by linarith [hneg i]
  exact le_trans hsum (le_max_right _ _)
lemma Q2c (n : ℕ) {t : ℝ} (ht : 0≤ t) (x : Fin (n+1)→ ℝ) :
  Qs n (t•x)=t*Qs n x:=by
 dsimp only [Qs]
 have h1 : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-(t•x) i) =
   t*Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i):=by
  apply le_antisymm
  ·refine Finset.sup'_le _ _ fun i _=>?_
   change -(t*x i)≤ t*_
   rw [← mul_neg]
   exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j=>-x j) (fMU i)) ht
  ·obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (n+1)=>-x j)
   rw [hi]
   have hle:=Finset.le_sup' (f:=fun j : Fin (n+1)=>-(t•x) j) (fMU i)
   change -(t*x i)≤ _ at hle
   rwa [← mul_neg] at hle
 have h2 : ∑ i : Fin (n+1),(t•x) i=t*∑ i : Fin (n+1),x i:=by
  rw [Finset.mul_sum];rfl
 rw [h1,h2,← mul_max_of_nonneg _ _ ht];ring
lemma Q17 (n : ℕ) (x : Fin (n+1)→ ℝ) :
  ‖x‖≤ Qs n x:=by
 rw [pi_norm_le_iff_of_nonneg (ZC n x)]
 intro i
 let M : ℝ:=max (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n+1)=>-x j)) (∑ j : Fin (n+1),x j)
 have hM_nn : 0≤ M:=by
  by_cases hneg : ∃ j : Fin (n+1),0≤ -x j
  ·rcases hneg with ⟨j,hj⟩
   exact le_trans hj (le_trans (Finset.le_sup' (fun k=>-x k) (fMU j)) (le_max_left _ _))
  ·push Not at hneg
   exact le_trans (Finset.sum_nonneg fun j _=>by linarith [hneg j]) (le_max_right _ _)
 have hneg_le : ∀ j : Fin (n+1),-x j≤ M:=fun j =>
  le_trans (Finset.le_sup' (fun k=>-x k) (fMU j)) (le_max_left _ _)
 have hsum_le : ∑ j : Fin (n+1),x j≤ M:=le_max_right _ _
 have hxi_upper : x i≤ ((n+1 : ℕ) : ℝ)*M:=by
  have hsplit : x i=(∑ j : Fin (n+1),x j)+∑ j∈Finset.univ.erase i,(-x j):=by
   rw [Finset.sum_neg_distrib,← Finset.add_sum_erase _ _ (fMU i)];ring
  have herase : ∑ j∈Finset.univ.erase i,(-x j)≤ ((n : ℕ) : ℝ)*M:=by
   calc ∑ j∈Finset.univ.erase i,(-x j)
    ≤ ∑ _j∈Finset.univ.erase i,M:=Finset.sum_le_sum fun j _=>hneg_le j
    _=(Finset.univ.erase i).card*M:=by rw [Finset.sum_const,nsmul_eq_mul]
    _=((n : ℕ) : ℝ)*M:=by
      rw [Finset.card_erase_of_mem (fMU i),Finset.card_univ,Fintype.card_fin]
      simp
  push_cast;linarith
 have hxi_lower : -x i≤ ((n+2 : ℕ) : ℝ)*M:=by
  have h1 : (1 : ℝ)≤ ((n+2 : ℕ) : ℝ):=by push_cast;linarith
  have h2 : M≤ ((n+2 : ℕ) : ℝ)*M:=le_mul_of_one_le_left hM_nn h1
  linarith [hneg_le i]
 rw [rNA,abs_le]
 refine ⟨by change -(((n+2 : ℕ) : ℝ)*M)≤ x i;linarith,?_⟩
 change x i≤ ((n+2 : ℕ) : ℝ)*M
 have : ((n+1 : ℕ) : ℝ)*M≤ ((n+2 : ℕ) : ℝ)*M:=by push_cast;nlinarith
 linarith
lemma XX (n : ℕ) (x : Fin (n+1)→ ℝ) :
  Qs n x≤ ((n+2 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ)*‖x‖:=by
 dsimp only [Qs]
 have h1 : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n+1)=>-x j)≤ ((n+1 : ℕ) : ℝ)*‖x‖:=by
  refine Finset.sup'_le _ _ fun j _=>?_
  have hj : |x j|≤ ‖x‖:=by simpa [rNA] using norm_le_pi_norm x j
  have h1n : (1 : ℝ)≤ ((n+1 : ℕ) : ℝ):=by push_cast;linarith
  nlinarith [neg_le_abs (x j),norm_nonneg x]
 have h2 : ∑ j : Fin (n+1),x j≤ ((n+1 : ℕ) : ℝ)*‖x‖:=by
  calc ∑ j : Fin (n+1),x j
   ≤ ∑ j : Fin (n+1),‖x‖:=Finset.sum_le_sum fun j _ =>
     le_trans (le_abs_self _) (by simpa [rNA] using norm_le_pi_norm x j)
   _=((n+1 : ℕ) : ℝ)*‖x‖:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hmax : max _ _≤ ((n+1 : ℕ) : ℝ)*‖x‖:=max_le h1 h2
 have hmul:=mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (n+2))
 linarith
lemma Xq (n : ℕ) {x : Fin (n+1)→ ℝ} (hx : x≠0) :
  0< Qs n x :=
 lt_of_lt_of_le (norm_pos_iff.mpr hx) (Q17 n x)
lemma Z5 (n : ℕ) (x : Fin (n+1)→ ℝ) :
  (∀ j : Fin (n+2),0≤ Xm (n+1) x j)↔Qs n x≤ 1:=by
 have hpos : (0 : ℝ)< ((n+2 : ℕ) : ℝ):=Nat.cast_pos.mpr (Nat.succ_pos _)
 have hinv : ((n+2 : ℕ) : ℝ)⁻¹*((n+2 : ℕ) : ℝ)=1:=inv_mul_cancel₀ (ne_of_gt hpos)
 constructor
 ·intro hall
  dsimp only [Qs]
  suffices h : max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i))
    (∑ i : Fin (n+1),x i)≤ ((n+2 : ℕ) : ℝ)⁻¹ by
   calc ((n+2 : ℕ) : ℝ)*max _ _≤ ((n+2 : ℕ) : ℝ)*((n+2 : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    _=1:=mul_inv_cancel₀ (ne_of_gt hpos)
  refine max_le (Finset.sup'_le _ _ fun i _=>?_) ?_
  ·have hi:=hall i.castSucc;simp only [Xm,Fin.snoc_castSucc] at hi;linarith
  ·have hl:=hall (Fin.last (n+1));simp only [Xm,Fin.snoc_last] at hl;linarith
 ·intro hle j
  dsimp only [Qs] at hle
  have hmax : max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i))
    (∑ i : Fin (n+1),x i)≤ ((n+2 : ℕ) : ℝ)⁻¹:=by
   have:=mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpos))
   rw [← mul_assoc,hinv,one_mul,mul_one] at this;exact this
  refine Fin.lastCases ?_ (fun i=>?_) j
  ·simp only [Xm,Fin.snoc_last];linarith [le_trans (le_max_right _ _) hmax]
  ·simp only [Xm,Fin.snoc_castSucc]
   have hi:=le_trans (Finset.le_sup' (fun k=>-x k) (fMU i)) (le_trans (le_max_left _ _) hmax)
   linarith
lemma Q0g (n : ℕ) (x : Fin (n+1)→ ℝ) :
  (∀ j : Fin (n+2),0< Xm (n+1) x j)↔Qs n x< 1:=by
 have hpos : (0 : ℝ)< ((n+2 : ℕ) : ℝ):=Nat.cast_pos.mpr (Nat.succ_pos _)
 have hinv : ((n+2 : ℕ) : ℝ)⁻¹*((n+2 : ℕ) : ℝ)=1:=inv_mul_cancel₀ (ne_of_gt hpos)
 constructor
 ·intro hall
  dsimp only [Qs]
  suffices h : max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i))
    (∑ i : Fin (n+1),x i)< ((n+2 : ℕ) : ℝ)⁻¹ by
   calc ((n+2 : ℕ) : ℝ)*max _ _< ((n+2 : ℕ) : ℝ)*((n+2 : ℕ) : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_left h hpos
    _=1:=mul_inv_cancel₀ (ne_of_gt hpos)
  refine max_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _=>?_) ?_
  ·have hi:=hall i.castSucc;simp only [Xm,Fin.snoc_castSucc] at hi;linarith
  ·have hl:=hall (Fin.last (n+1));simp only [Xm,Fin.snoc_last] at hl;linarith
 ·intro hlt j
  dsimp only [Qs] at hlt
  have hmax : max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1)=>-x i))
    (∑ i : Fin (n+1),x i)< ((n+2 : ℕ) : ℝ)⁻¹:=by
   have:=mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
   rw [← mul_assoc,hinv,one_mul,mul_one] at this;exact this
  refine Fin.lastCases ?_ (fun i=>?_) j
  ·simp only [Xm,Fin.snoc_last];linarith [lt_of_le_of_lt (le_max_right _ _) hmax]
  ·simp only [Xm,Fin.snoc_castSucc]
   have hi:=lt_of_le_of_lt (le_trans (Finset.le_sup' (fun k=>-x k) (fMU i)) (le_max_left _ _)) hmax
   linarith
def QC (n : ℕ) (x : Fin (n+1)→ ℝ) : Fin (n+1)→ ℝ :=
 if x=0 then 0 else (‖x‖ / Qs n x)•x
def Qy (n : ℕ) (y : Fin (n+1)→ ℝ) : Fin (n+1)→ ℝ :=
 if y=0 then 0 else (Qs n y / ‖y‖)•y
lemma Zg (n : ℕ) (x : Fin (n+1)→ ℝ) :
  Qs n (QC n x)=‖x‖:=by
 by_cases hx : x=0
 ·subst hx
  dsimp only [QC];rw [if_pos rfl,norm_zero]
  have hle:=XX n 0
  rw [norm_zero,mul_zero] at hle
  exact le_antisymm hle (ZC n 0)
 ·dsimp only [QC];rw [if_neg hx]
  have hg : 0< Qs n x:=Xq n hx
  rw [Q2c n (div_nonneg (norm_nonneg x) (le_of_lt hg))]
  exact div_mul_cancel₀ _ (ne_of_gt hg)
lemma Zx (n : ℕ) (y : Fin (n+1)→ ℝ) :
  ‖Qy n y‖=Qs n y:=by
 by_cases hy : y=0
 ·subst hy
  dsimp only [Qy];rw [if_pos rfl,norm_zero]
  have hle:=XX n 0
  rw [norm_zero,mul_zero] at hle
  exact (le_antisymm hle (ZC n 0)).symm
 ·dsimp only [Qy];rw [if_neg hy,norm_smul,rNA]
  have hn : 0< ‖y‖:=norm_pos_iff.mpr hy
  rw [abs_of_nonneg (div_nonneg (ZC n y) (le_of_lt hn))]
  exact div_mul_cancel₀ _ (ne_of_gt hn)
lemma Q3b (n : ℕ) (x : Fin (n+1)→ ℝ) :
  Qy n (QC n x)=x:=by
 by_cases hx : x=0
 ·subst hx;simp [QC,Qy]
 ·have hg : 0< Qs n x:=Xq n hx
  have hn : 0< ‖x‖:=norm_pos_iff.mpr hx
  have hc : 0< ‖x‖ / Qs n x:=div_pos hn hg
  have hne : QC n x≠0:=by
   dsimp only [QC];rw [if_neg hx];exact smul_ne_zero (ne_of_gt hc) hx
  have hg_to : Qs n (QC n x)=‖x‖:=Zg n x
  have hn_to : ‖QC n x‖=(‖x‖ / Qs n x)*‖x‖:=by
   dsimp only [QC];rw [if_neg hx,norm_smul,rNA,abs_of_pos hc]
  dsimp only [Qy];rw [if_neg hne,hg_to,hn_to]
  dsimp only [QC];rw [if_neg hx,smul_smul]
  have h1 : ‖x‖ / (‖x‖ / Qs n x*‖x‖)*(‖x‖ / Qs n x)=1:=by
   field_simp [ne_of_gt hn,ne_of_gt hg]
  rw [h1,one_smul]
lemma Q36 (n : ℕ) (y : Fin (n+1)→ ℝ) :
  QC n (Qy n y)=y:=by
 by_cases hy : y=0
 ·subst hy;simp [QC,Qy]
 ·have hg : 0< Qs n y:=Xq n hy
  have hn : 0< ‖y‖:=norm_pos_iff.mpr hy
  have hc : 0< Qs n y / ‖y‖:=div_pos hg hn
  have hne : Qy n y≠0:=by
   dsimp only [Qy];rw [if_neg hy];exact smul_ne_zero (ne_of_gt hc) hy
  have hn_from : ‖Qy n y‖=Qs n y:=Zx n y
  have hg_from : Qs n (Qy n y)=(Qs n y / ‖y‖)*Qs n y:=by
   dsimp only [Qy];rw [if_neg hy,Q2c n (le_of_lt hc)]
  dsimp only [QC];rw [if_neg hne,hn_from,hg_from]
  dsimp only [Qy];rw [if_neg hy,smul_smul]
  have h1 : Qs n y / (Qs n y / ‖y‖*Qs n y)*(Qs n y / ‖y‖)=1:=by
   field_simp [ne_of_gt hn,ne_of_gt hg]
  rw [h1,one_smul]
lemma Q1f (n : ℕ) : Continuous (QC n):=by
 rw [continuous_iff_continuousAt]
 intro x
 by_cases hx : x=0
 ·subst hx
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun y hy=>?_⟩
  rw [dZR] at hy
  dsimp only [QC];rw [if_pos rfl,dZR]
  by_cases hy0 : y=0
  ·rw [if_pos hy0,norm_zero];exact hε
  ·rw [if_neg hy0,norm_smul,rNA]
   have hg : 0< Qs n y:=Xq n hy0
   have hle1 : ‖y‖ / Qs n y≤ 1:=(div_le_one hg).mpr (Q17 n y)
   rw [abs_of_nonneg (div_nonneg (norm_nonneg y) (le_of_lt hg))]
   nlinarith [norm_nonneg y]
 ·have hopen : IsOpen ({ y : Fin (n+1)→ ℝ | y≠0 }) :=
   (isClosed_singleton (x:=(0 : Fin (n+1)→ ℝ))).isOpen_compl
  have hcont : ContinuousOn (fun y : Fin (n+1)→ ℝ=>(‖y‖ / Qs n y)•y) { y | y≠0 } :=
   (continuous_norm.continuousOn.div (Q0j n).continuousOn
    fun y hy=>ne_of_gt (Xq n hy)).smul continuousOn_id
  exact (hcont.continuousAt (hopen.mem_nhds hx)).congr
   (Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy=>by dsimp only [QC];rw [if_neg hy])
lemma Q12 (n : ℕ) : Continuous (Qy n):=by
 rw [continuous_iff_continuousAt]
 intro y
 by_cases hy : y=0
 ·subst hy
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ:=((n+2 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ)
  have hC : 0< C:=by dsimp only [C];positivity
  refine ⟨ε / C,div_pos hε hC,fun x hx=>?_⟩
  rw [dZR] at hx
  have h0 : Qy n 0=0:=if_pos rfl
  rw [h0,dZR,Zx]
  calc Qs n x≤ C*‖x‖:=XX n x
   _< C*(ε / C):=mul_lt_mul_of_pos_left hx hC
   _=ε:=mul_div_cancel₀ _ (ne_of_gt hC)
 ·have hopen : IsOpen ({ x : Fin (n+1)→ ℝ | x≠0 }) :=
   (isClosed_singleton (x:=(0 : Fin (n+1)→ ℝ))).isOpen_compl
  have hcont : ContinuousOn (fun x : Fin (n+1)→ ℝ=>(Qs n x / ‖x‖)•x) { x | x≠0 } :=
   ((Q0j n).continuousOn.div continuous_norm.continuousOn
    fun x hx=>norm_ne_zero_iff.mpr hx).smul continuousOn_id
  exact (hcont.continuousAt (hopen.mem_nhds hy)).congr
   (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun x hx=>by dsimp only [Qy];rw [if_neg hx])
def Qe : (n : ℕ) →
  mCB (0 : Fin n→ ℝ) 1 ≃ₜ stdSimplex ℝ (Fin (n+1))
 | 0 =>
  {toFun:=fun _=>⟨fun _=>1,fun _=>zero_le_one,by simp⟩
   invFun:=fun _=>⟨0,Metric.mem_closedBall_self zero_le_one⟩
   left_inv:=fun v=>sEx (Subsingleton.elim _ _)
   right_inv:=fun u=>sEx (funext fun i=>by
    have hsum : ∑ j : Fin 1,u.1 j=1:=u.2.2
    rw [Fin.sum_univ_one] at hsum
    have hi : i=0:=Fin.eq_zero i
    rw [hi,hsum])
   continuous_toFun:=cK
   continuous_invFun:=cK }
 | n+1 =>
  {toFun:=fun v =>
    ⟨Xm (n+1) (QC n v.1),
    (Z5 n _).mpr (by
      rw [Zg];have h:=mCm.mp v.2;rwa [dZR] at h),
    Q4l (n+1) _⟩
   invFun:=fun u =>
    ⟨Qy n (Q0x (n+1) u.1),by
     rw [mCm,dZR,Zx]
     refine (Z5 n _).mp fun j=>?_
     rw [Q16 (n+1) u.1 u.2.2];exact u.2.1 j⟩
   left_inv:=fun v=>by
    apply sEx;dsimp only
    rw [Q3h,Q3b]
   right_inv:=fun u=>by
    apply sEx;dsimp only
    rw [Q36,Q16 (n+1) u.1 u.2.2]
   continuous_toFun:=cMk
    ((Q2k (n+1)).comp ((Q1f n).comp cV)) _
   continuous_invFun:=cMk
    ((Q12 n).comp ((Q2o (n+1)).comp cV)) _ }
lemma ZP (n : ℕ) (v : mCB (0 : Fin n→ ℝ) 1) :
  (∀ i : Fin (n+1),0< (Qe n v).1 i)↔v.1∈mB (0 : Fin n→ ℝ) 1:=by
 cases n with
 | zero =>
  change (∀ _ : Fin 1,(0 : ℝ)< 1)↔v.1∈mB 0 1
  rw [mBm,dZR]
  have hv0 : ‖v.1‖=0:=by
   have : v.1=0:=Subsingleton.elim _ _
   rw [this,norm_zero]
  rw [hv0];exact ⟨fun _=>zero_lt_one,fun _ _=>zero_lt_one⟩
 | succ n =>
  change (∀ j : Fin (n+2),0< Xm (n+1) (QC n v.1) j)↔v.1∈mB 0 1
  rw [Q0g,Zg,mBm,dZR]
end
section
structure AbsSimp (V : Type u) where
 simplices : Set (Finset V)
 nonempty_of_mem : ∀ {σ},σ∈simplices→ σ.Nonempty
 down_closed : ∀ {σ τ},σ∈simplices→ τ⊆σ→ τ.Nonempty→ τ∈simplices
def XP {V : Type u} (M : AbsSimp V) : Type u :=
 {t : V →₀ ℝ // (∀ v,0≤ t v)∧(t.sum fun _ r=>r)=1∧t.support∈M.simplices }
abbrev XL {V : Type u} (M : AbsSimp V) (n : ℕ) : Type u :=
 {σ : Finset V // σ∈M.simplices∧σ.card=n+1 }
def Qa {V : Type u} {M : AbsSimp V} {n : ℕ}
  (σ : XL M n) : Fin (n+1) ≃ σ.1 :=
 (σ.1.equivFinOfCardEq σ.2.2).symm
def Zk {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (v : mCB (0 : Fin n→ ℝ) 1) : V →₀ ℝ :=
 ∑ i : Fin (n+1),Finsupp.single (Qa σ i).1 ((Qe n v).1 i)
lemma Q1s {ι V : Type*} (s : Finset ι) (g : ι→ V →₀ ℝ) :
  (∑ i∈s,g i).sum (fun _ r=>r)=∑ i∈s,(g i).sum (fun _ r=>r):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a t ha ih =>
  rw [Finset.sum_insert ha,Finset.sum_insert ha,
   Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),ih]
def QG {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (v : mCB (0 : Fin n→ ℝ) 1) : XP M :=
 ⟨Zk M n σ v,by
  classical
  have hsum : (Zk M n σ v).sum (fun _ r=>r)=1:=by
   dsimp only [Zk]
   rw [Q1s]
   have h1 : ∑ i : Fin (n+1),(Finsupp.single (Qa σ i).1 ((Qe n v).1 i)).sum (fun _ r=>r) =
     ∑ i : Fin (n+1),(Qe n v).1 i :=
    Finset.sum_congr rfl fun i _=>Finsupp.sum_single_index rfl
   rw [h1];exact (Qe n v).2.2
  refine ⟨fun w=>?_,hsum,?_⟩
  ·dsimp only [Zk];rw [Finsupp.finsetSum_apply]
   exact Finset.sum_nonneg fun i _=>by
    rw [Finsupp.single_apply];split_ifs
    ·exact (Qe n v).2.1 i
    ·exact le_rfl
  ·have hsub : (Zk M n σ v).support⊆σ.1:=by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw
    dsimp only [Zk] at hw;rw [Finsupp.finsetSum_apply] at hw
    by_contra hnot
    apply hw
    refine Finset.sum_eq_zero fun i _=>?_
    rw [Finsupp.single_apply,if_neg (fun heq=>hnot (by rw [← heq];exact (Qa σ i).2))]
   have hne : (Zk M n σ v).support.Nonempty:=by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hf0 : Zk M n σ v=0:=Finsupp.support_eq_empty.mp hemp
    rw [hf0,Finsupp.sum_zero_index] at hsum;norm_num at hsum
   exact M.down_closed σ.2.1 hsub hne⟩
lemma QS {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (v : mCB (0 : Fin n→ ℝ) 1) (i : Fin (n+1)) :
  (QG M n σ v).1 (Qa σ i).1=(Qe n v).1 i:=by
 classical
 change (∑ j : Fin (n+1),Finsupp.single (Qa σ j).1 ((Qe n v).1 j)) (Qa σ i).1=_
 rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
 ·rw [Finsupp.single_eq_same]
 ·intro j _ hji
  rw [Finsupp.single_apply,if_neg]
  intro heq;exact hji ((Qa σ).injective (sEx heq))
 ·intro h;exact (h (fMU i)).elim
lemma X5 {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (v : mCB (0 : Fin n→ ℝ) 1) {w : V} (hw : w∉σ.1) :
  (QG M n σ v).1 w=0:=by
 classical
 change (∑ j : Fin (n+1),Finsupp.single (Qa σ j).1 ((Qe n v).1 j)) w=0
 rw [Finsupp.finsetSum_apply]
 refine Finset.sum_eq_zero fun j _=>?_
 rw [Finsupp.single_apply,if_neg (fun heq=>hw (by rw [← heq];exact (Qa σ j).2))]
lemma Xw {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (v : mCB (0 : Fin n→ ℝ) 1) :
  (QG M n σ v).1.support=σ.1↔v.1∈mB (0 : Fin n→ ℝ) 1:=by
 rw [← ZP]
 constructor
 ·intro heq i
  have hmem : (Qa σ i).1∈(QG M n σ v).1.support:=heq.symm ▸ (Qa σ i).2
  rw [Finsupp.mem_support_iff,QS] at hmem
  exact lt_of_le_of_ne ((Qe n v).2.1 i) (Ne.symm hmem)
 ·intro hpos
  ext w
  rw [Finsupp.mem_support_iff]
  constructor
  ·intro hne
   by_contra hnot;exact hne (X5 M n σ v hnot)
  ·intro hw
   let i:=(Qa σ).symm ⟨w,hw⟩
   have hi : (Qa σ i).1=w:=cA Subtype.val ((Qa σ).apply_symm_apply ⟨w,hw⟩)
   rw [← hi,QS]
   exact ne_of_gt (hpos i)
instance instTopologicalSpaceSimpGeom {V : Type u} (M : AbsSimp V) :
  tSp (XP M) :=
 ⨆ p : Σ n : ℕ,XL M n,TopologicalSpace.coinduced (QG M p.1 p.2) inferInstance
lemma ZM {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n) :
  Continuous (QG M n σ) :=
 continuous_iff_coinduced_le.mpr (le_iSup (fun p : Σ m,XL M m =>
  TopologicalSpace.coinduced (QG M p.1 p.2) inferInstance) ⟨n,σ⟩)
lemma ZN {V : Type u} (M : AbsSimp V) (w : V) :
  Continuous (fun t : XP M=>t.1 w):=by
 classical
 rw [continuous_iff_le_induced]
 refine iSup_le fun ⟨n,σ⟩=>?_
 rw [coinduced_le_iff_le_induced,← continuous_iff_le_induced,continuous_induced_rng]
 change Continuous (fun v : mCB (0 : Fin n→ ℝ) 1=>(QG M n σ v).1 w)
 by_cases hw : w∈σ.1
 ·let i:=(Qa σ).symm ⟨w,hw⟩
  have hi : (Qa σ i).1=w:=cA Subtype.val ((Qa σ).apply_symm_apply ⟨w,hw⟩)
  have heq : (fun v : mCB (0 : Fin n→ ℝ) 1=>(QG M n σ v).1 w) =
    fun v=>(Qe n v).1 i:=funext fun v=>by rw [← hi,QS]
  rw [heq]
  exact (continuous_apply i).comp (cV.comp (Qe n).continuous)
 ·have heq : (fun v : mCB (0 : Fin n→ ℝ) 1=>(QG M n σ v).1 w)=fun _=>0 :=
   funext fun v=>X5 M n σ v hw
  rw [heq];exact cK
instance instT2SpaceSimpGeom {V : Type u} (M : AbsSimp V) : T2Space (XP M):=by
 have hcont : Continuous (fun t : XP M=>(t.1 : V→ ℝ)) :=
  continuous_pi fun w=>ZN M w
 have hinj : Function.Injective (fun t : XP M=>(t.1 : V→ ℝ)) :=
  fun t₁ t₂ h=>sEx (Finsupp.ext fun w=>congrFun h w)
 exact T2Space.of_injective_continuous hinj hcont
def Z2 {n : ℕ} (v : Fin n→ ℝ) :
  mCB (0 : Fin n→ ℝ) 1 :=
 if h : ‖v‖≤ 1 then ⟨v,by rwa [mCm,dZR]⟩
 else ⟨‖v‖⁻¹•v,by
  rw [mCm,dZR,norm_smul,norm_inv,norm_norm]
  have hpos : 0< ‖v‖:=by linarith [not_le.mp h]
  rw [inv_mul_cancel₀ (ne_of_gt hpos)]⟩
lemma Xj {n : ℕ} {v : Fin n→ ℝ} (hv : v∈mCB (0 : Fin n→ ℝ) 1) :
  Z2 v=⟨v,hv⟩:=by
 have hle : ‖v‖≤ 1:=by rwa [mCm,dZR] at hv
 dsimp only [Z2];rw [dif_pos hle]
def X3 {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n) :
  PartialEquiv (Fin n→ ℝ) (XP M):=by
 classical
 refine
  {toFun:=fun v=>QG M n σ (Z2 v)
   invFun:=fun t =>
    if h : t.1.support⊆σ.1 then
     ((Qe n).symm ⟨fun i=>t.1 (Qa σ i).1,
      fun i=>t.2.1 _,
      by
       have h1 : ∑ i : Fin (n+1),t.1 (Qa σ i).1=∑ w∈σ.1,t.1 w:=by
        rw [← Finset.sum_attach σ.1 (fun w=>t.1 w)]
        exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
       rw [h1,← Finsupp.sum_of_support_subset t.1 h (fun _ r=>r) (fun _ _=>rfl)]
       exact t.2.2.1⟩).1
    else 0
   source:=mB (0 : Fin n→ ℝ) 1
   target:={ t : XP M | t.1.support=σ.1 }
   map_source':=fun v hv=>by
    change (QG M n σ (Z2 v)).1.support=σ.1
    rw [Xj (bSC hv),Xw]
    exact hv
   map_target':=fun t ht=>by
    have hsub : t.1.support⊆σ.1:=le_of_eq ht
    change (if h : t.1.support⊆σ.1 then _ else 0)∈mB 0 1
    rw [dif_pos hsub]
    let u : stdSimplex ℝ (Fin (n+1)):=⟨fun i=>t.1 (Qa σ i).1,fun i=>t.2.1 _,by
     have h1 : ∑ i : Fin (n+1),t.1 (Qa σ i).1=∑ w∈σ.1,t.1 w:=by
      rw [← Finset.sum_attach σ.1 (fun w=>t.1 w)]
      exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
     rw [h1,← Finsupp.sum_of_support_subset t.1 hsub (fun _ r=>r) (fun _ _=>rfl)]
     exact t.2.2.1⟩
    rw [← ZP n ((Qe n).symm u),(Qe n).apply_symm_apply]
    intro i
    have hmem : (Qa σ i).1∈t.1.support:=by
     change t.1.support=σ.1 at ht;rw [ht];exact (Qa σ i).2
    rw [Finsupp.mem_support_iff] at hmem
    exact lt_of_le_of_ne (t.2.1 _) (Ne.symm hmem)
   left_inv':=fun v hv=>by
    have hmem : v∈mCB (0 : Fin n→ ℝ) 1:=bSC hv
    have hsupp : (QG M n σ ⟨v,hmem⟩).1.support=σ.1:=(Xw M n σ ⟨v,hmem⟩).mpr hv
    change (if h : (QG M n σ (Z2 v)).1.support⊆σ.1 then _ else 0)=v
    rw [Xj hmem,dif_pos (le_of_eq hsupp)]
    change ((Qe n).symm _).1=(⟨v,hmem⟩ : mCB (0 : Fin n→ ℝ) 1).1
    apply cA Subtype.val
    rw [(Qe n).symm_apply_eq]
    exact sEx (funext fun i=>QS M n σ ⟨v,hmem⟩ i)
   right_inv':=fun t ht=>by
    have hsub : t.1.support⊆σ.1:=le_of_eq ht
    change QG M n σ (Z2 (if h : t.1.support⊆σ.1 then _ else 0))=t
    rw [dif_pos hsub]
    let u : stdSimplex ℝ (Fin (n+1)):=⟨fun i=>t.1 (Qa σ i).1,fun i=>t.2.1 _,by
     have h1 : ∑ i : Fin (n+1),t.1 (Qa σ i).1=∑ w∈σ.1,t.1 w:=by
      rw [← Finset.sum_attach σ.1 (fun w=>t.1 w)]
      exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
     rw [h1,← Finsupp.sum_of_support_subset t.1 hsub (fun _ r=>r) (fun _ _=>rfl)]
     exact t.2.2.1⟩
    rw [Xj ((Qe n).symm u).2]
    apply sEx;ext w
    by_cases hw : w∈σ.1
    ·let i:=(Qa σ).symm ⟨w,hw⟩
     have hi : (Qa σ i).1=w:=cA Subtype.val ((Qa σ).apply_symm_apply ⟨w,hw⟩)
     rw [← hi,QS,(Qe n).apply_symm_apply]
    ·rw [X5 M n σ _ hw]
     by_contra hne
     exact hw (hsub (Finsupp.mem_support_iff.mpr (Ne.symm hne))) }
lemma XT {V : Type u} (M : AbsSimp V) (n : ℕ) (σ : XL M n)
  (t : XP M) (hsub : t.1.support⊆σ.1) :
  t∈(X3 M n σ) '' mCB (0 : Fin n→ ℝ) 1:=by
 classical
 let u : stdSimplex ℝ (Fin (n+1)):=⟨fun i=>t.1 (Qa σ i).1,fun i=>t.2.1 _,by
  have h1 : ∑ i : Fin (n+1),t.1 (Qa σ i).1=∑ w∈σ.1,t.1 w:=by
   rw [← Finset.sum_attach σ.1 (fun w=>t.1 w)]
   exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
  rw [h1,← Finsupp.sum_of_support_subset t.1 hsub (fun _ r=>r) (fun _ _=>rfl)]
  exact t.2.2.1⟩
 refine ⟨((Qe n).symm u).1,((Qe n).symm u).2,?_⟩
 change QG M n σ (Z2 ((Qe n).symm u).1)=t
 rw [Xj ((Qe n).symm u).2]
 apply sEx;ext w
 by_cases hw : w∈σ.1
 ·let i:=(Qa σ).symm ⟨w,hw⟩
  have hi : (Qa σ i).1=w:=cA Subtype.val ((Qa σ).apply_symm_apply ⟨w,hw⟩)
  rw [← hi,QS,(Qe n).apply_symm_apply]
 ·rw [X5 M n σ _ hw]
  by_contra hne
  exact hw (hsub (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
instance instCWComplexSimpGeom {V : Type u} (M : AbsSimp V) :
  Topology.CWComplex (sU : Set (XP M)):=by
 classical
 refine Topology.CWComplex.mk (XL M) (X3 M) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·intro n σ;rfl
 ·intro n σ
  rw [cDR]
  have heq : (mCB (0 : Fin n→ ℝ) 1).domRestrict (X3 M n σ)=QG M n σ :=
   funext fun v=>by change QG M n σ (Z2 v.1)=QG M n σ v;rw [Xj v.2]
  exact heq ▸ ZM M n σ
 ·intro n σ
  rw [cDR]
  let g : (X3 M n σ).target→ stdSimplex ℝ (Fin (n+1)):=fun t =>
   ⟨fun i=>t.1.1 (Qa σ i).1,fun i=>t.1.2.1 _,by
    have hsub : t.1.1.support⊆σ.1:=le_of_eq t.2
    have h1 : ∑ i : Fin (n+1),t.1.1 (Qa σ i).1=∑ w∈σ.1,t.1.1 w:=by
     rw [← Finset.sum_attach σ.1 (fun w=>t.1.1 w)]
     exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
    rw [h1,← Finsupp.sum_of_support_subset t.1.1 hsub (fun _ r=>r) (fun _ _=>rfl)]
    exact t.1.2.2.1⟩
  have hg : Continuous g:=cMk
   (continuous_pi fun i=>(ZN M (Qa σ i).1).comp cV) _
  have heq : (X3 M n σ).target.domRestrict (X3 M n σ).symm =
    fun t=>((Qe n).symm (g t)).1:=by
   funext t
   have hsub : t.1.1.support⊆σ.1:=le_of_eq t.2
   change (if h : t.1.1.support⊆σ.1 then _ else 0)=_
   rw [dif_pos hsub]
  exact heq ▸ cV.comp ((Qe n).symm.continuous.comp hg)
 ·rintro ⟨n₁,σ₁⟩ _ ⟨n₂,σ₂⟩ _ hne
  change Disjoint _ _
  rw [sDL]
  rintro t ⟨v₁,hv₁,rfl⟩ ⟨v₂,hv₂,hEq⟩
  have h1 : (X3 M n₁ σ₁ v₁).1.support=σ₁.1:=by
   change (QG M n₁ σ₁ (Z2 v₁)).1.support=σ₁.1
   rw [Xj (bSC hv₁),Xw];exact hv₁
  have h2 : (X3 M n₂ σ₂ v₂).1.support=σ₂.1:=by
   change (QG M n₂ σ₂ (Z2 v₂)).1.support=σ₂.1
   rw [Xj (bSC hv₂),Xw];exact hv₂
  have hσ : σ₁.1=σ₂.1:=h1.symm.trans (hEq ▸ h2)
  have hn : n₁=n₂:=by
   have hc : σ₁.1.card=σ₂.1.card:=cA Finset.card hσ
   rw [σ₁.2.2,σ₂.2.2] at hc;omega
  subst hn
  exact hne (Sigma.ext rfl (heq_of_eq (sEx hσ)))
 ·intro n σ
  let I : ∀ m : ℕ,Finset (XL M m):=fun m =>
   ((σ.1.powerset.filter (fun τ=>τ.Nonempty∧τ.card=m+1)).attach).image fun τ =>
    ⟨τ.1,M.down_closed σ.2.1 (Finset.mem_powerset.mp (fMF.mp τ.2).1)
     (fMF.mp τ.2).2.1,(fMF.mp τ.2).2.2⟩
  refine ⟨I,fun v hv=>?_⟩
  let t:=X3 M n σ v
  have hv_cl : v∈mCB (0 : Fin n→ ℝ) 1:=sSC hv
  have hv_not : v∉mB (0 : Fin n→ ℝ) 1:=by
   rw [mSm] at hv;rw [mBm,not_lt];exact ge_of_eq hv
  have hne_σ : t.1.support≠σ.1:=by
   intro heq
   have h1 : (QG M n σ ⟨v,hv_cl⟩).1.support=σ.1:=by
    dsimp only [t,X3] at heq;rwa [Xj hv_cl] at heq
   exact hv_not ((Xw M n σ ⟨v,hv_cl⟩).mp h1)
  have hsub : t.1.support⊆σ.1:=by
   intro w hw
   by_contra hnot
   have hz : t.1 w=0:=by
    change (QG M n σ (Z2 v)).1 w=0
    exact X5 M n σ _ hnot
   exact (Finsupp.mem_support_iff.mp hw) hz
  have hssub : t.1.support ⊂ σ.1:=ssubset_iff_subset_ne.mpr ⟨hsub,hne_σ⟩
  have hne_supp : t.1.support.Nonempty:=M.nonempty_of_mem t.2.2.2
  have hcard_pos : 0< t.1.support.card:=Finset.card_pos.mpr hne_supp
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
  have hmn : m< n:=by
   have hlt:=Finset.card_lt_card hssub
   rw [σ.2.2,hm] at hlt;omega
  let τ : XL M m:=⟨t.1.support,t.2.2.2,hm⟩
  have hτI : τ∈I m:=by
   dsimp only [I]
   rw [fMI]
   refine ⟨⟨t.1.support,fMF.mpr ⟨Finset.mem_powerset.mpr hsub,hne_supp,hm⟩⟩,
    Finset.mem_attach _ _,sEx rfl⟩
  exact sIU.mpr ⟨m,sIU.mpr ⟨hmn,sIU.mpr ⟨τ,sIU.mpr ⟨hτI,
   XT M m τ t Set.Subset.rfl⟩⟩⟩⟩
 ·intro A _ hA
  rw [← isOpen_compl_iff]
  change @IsOpen _ (⨆ p : Σ n : ℕ,XL M n,TopologicalSpace.coinduced (QG M p.1 p.2) inferInstance) Aᶜ
  rw [isOpen_iSup_iff]
  rintro ⟨n,σ⟩
  rw [isOpen_coinduced,← isClosed_compl_iff]
  have hcl:=(hA n σ).preimage (ZM M n σ)
  convert hcl using 1
  ext v
  simp only [sPe,Set.mem_compl_iff,not_not,sIn]
  refine ⟨fun hv=>⟨hv,⟨v.1,v.2,by change QG M n σ (Z2 v.1)=_;rw [Xj v.2]⟩⟩,
   And.left⟩
 ·ext t
  simp only [sIU,sUn,iff_true]
  have hne : t.1.support.Nonempty:=M.nonempty_of_mem t.2.2.2
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hne))
  let σ : XL M m:=⟨t.1.support,t.2.2.2,hm⟩
  exact ⟨m,σ,XT M m σ t Set.Subset.rfl⟩
end
section
theorem Q1v {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (W : Set E) (hW : IsOpen W) :
  ∃ (L : Type u) (_ : tSp L) (_ : T2Space L)
   (_ : Topology.CWComplex (sU : Set L))
   (φ : C(W,L)) (ψ : C(L,W)),
   Nonempty (cH (ψ.comp φ) (cId W)):=by
 classical
 have hrad : ∀ x : W,∃ r : ℝ,0< r∧mB x.1 (2*r)⊆W:=fun x=>by
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hW x.1 x.2
  exact ⟨ε / 2,half_pos hε,by simpa [mul_div_cancel₀] using hball⟩
 choose r hr_pos hr_ball using hrad
 let M : AbsSimp W :=
  {simplices:={ σ : Finset W | σ.Nonempty∧∃ z : W,∀ x∈σ,z.1∈mB x.1 (r x) }
   nonempty_of_mem:=fun h=>h.1
   down_closed:=fun h hsub hne=>⟨hne,h.2.choose,fun x hx=>h.2.choose_spec x (hsub hx)⟩ }
 let U : W→ Set W:=fun x=>(Subtype.val : W→ E) ⁻¹' mB x.1 (r x)
 have hU_open : ∀ x : W,IsOpen (U x):=fun x=>Metric.isOpen_ball.preimage cV
 have hU_cov : (sU : Set W)⊆⋃ x : W,U x:=fun w _ =>
  sIU.mpr ⟨w,Metric.mem_ball_self (hr_pos w)⟩
 obtain ⟨ρ,hρ_sub⟩:=PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cov
 have hfin_supp : ∀ w : W,(Function.support (fun x : W=>ρ x w)).Finite:=fun w=>by
  obtain ⟨V,hVw,hVfin⟩:=ρ.locallyFinite w
  refine hVfin.subset fun x hx=>⟨w,hx,mem_of_mem_nhds hVw⟩
 let φRaw (w : W) : W →₀ ℝ:=Finsupp.ofSupportFinite (fun x=>ρ x w) (hfin_supp w)
 have hφ_sum : ∀ w : W,(φRaw w).sum (fun _ c=>c)=1:=fun w=>by
  have h1:=ρ.sum_eq_one (sUn w)
  rw [finsum_eq_sum_of_support_subset _ (show Function.support (fun x=>ρ x w)⊆(φRaw w).support from
   fun x hx=>by
    rw [Finset.mem_coe,Finsupp.mem_support_iff]
    change (Finsupp.ofSupportFinite (fun x=>ρ x w) (hfin_supp w)) x≠0
    rw [Finsupp.ofSupportFinite_coe];exact hx)] at h1
  exact h1
 have hφ_mem : ∀ w : W,(∀ x,0≤ φRaw w x)∧((φRaw w).sum fun _ c=>c)=1∧(φRaw w).support∈M.simplices:=fun w=>by
  refine ⟨fun x=>ρ.nonneg x w,hφ_sum w,?_,w,fun x hx=>?_⟩
  ·by_contra hemp
   rw [Finset.not_nonempty_iff_eq_empty] at hemp
   have h0 : φRaw w=0:=Finsupp.support_eq_empty.mp hemp
   have h1:=hφ_sum w;rw [h0,Finsupp.sum_zero_index] at h1;norm_num at h1
  ·rw [Finsupp.mem_support_iff] at hx
   exact hρ_sub x (subset_tsupport (ρ x) hx)
 let φFun : W→ XP M:=fun w=>⟨φRaw w,hφ_mem w⟩
 have hφ_cont : Continuous φFun:=by
  rw [continuous_iff_continuousAt]
  intro w₀
  obtain ⟨V0,hV0_nhds,hV0_fin⟩:=ρ.locallyFinite_tsupport w₀
  obtain ⟨V1,hV1_sub,hV1_open,hw₀V1⟩:=mem_nhds_iff.mp hV0_nhds
  let F : Finset W:=hV0_fin.toFinset
  let F₁ : Finset W:=F.filter (fun x=>w₀∈tsupport (ρ x))
  let F₂ : Finset W:=F.filter (fun x=>w₀∉tsupport (ρ x))
  let V : Set W:=V1∩⋂ x∈F₂,(tsupport (ρ x))ᶜ
  have hV_open : IsOpen V :=
   hV1_open.inter (isOpen_biInter_finset fun x _=>(isClosed_tsupport (ρ x)).isOpen_compl)
  have hw₀V : w₀∈V:=⟨hw₀V1,Set.mem_iInter₂.mpr fun x hx=>(fMF.mp hx).2⟩
  have hsupp_sub : ∀ w∈V,(φRaw w).support⊆F₁:=fun w hw x hx=>by
   have hx_ts : w∈tsupport (ρ x):=subset_tsupport (ρ x) (Finsupp.mem_support_iff.mp hx)
   have hxF : x∈F:=hV0_fin.mem_toFinset.mpr ⟨w,hx_ts,hV1_sub hw.1⟩
   refine fMF.mpr ⟨hxF,?_⟩
   by_contra hnot
   have hxF2 : x∈F₂:=fMF.mpr ⟨hxF,hnot⟩
   exact (Set.mem_iInter₂.mp hw.2 x hxF2) hx_ts
  have hF₁_ne : F₁.Nonempty:=(M.nonempty_of_mem (hφ_mem w₀).2.2).mono (hsupp_sub w₀ hw₀V)
  have hF₁_mem : F₁∈M.simplices:=⟨hF₁_ne,w₀,fun x hx=>hρ_sub x (fMF.mp hx).2⟩
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hF₁_ne))
  let σ : XL M m:=⟨F₁,hF₁_mem,hm⟩
  let uMap : V→ stdSimplex ℝ (Fin (m+1)):=fun w =>
   ⟨fun i=>ρ (Qa σ i).1 w.1,fun i=>ρ.nonneg _ _,by
    have h1 : ∑ i : Fin (m+1),ρ (Qa σ i).1 w.1=∑ x∈F₁,φRaw w.1 x:=by
     rw [← Finset.sum_attach F₁ (fun x=>φRaw w.1 x)]
     exact Fintype.sum_equiv (Qa σ) _ _ (fun _=>rfl)
    rw [h1,← Finsupp.sum_of_support_subset (φRaw w.1) (hsupp_sub w.1 w.2) (fun _ c=>c) (fun _ _=>rfl)]
    exact hφ_sum w.1⟩
  have huMap_cont : Continuous uMap :=
   cMk (continuous_pi fun i=>(ρ (Qa σ i).1).continuous.comp cV) _
  have hcont_on : ContinuousOn φFun V:=by
   rw [cDR]
   have heq : V.domRestrict φFun=fun w : V=>QG M m σ ((Qe m).symm (uMap w)):=by
    funext w
    apply sEx;ext x
    by_cases hx : x∈F₁
    ·let i:=(Qa σ).symm ⟨x,hx⟩
     have hi : (Qa σ i).1=x:=cA Subtype.val ((Qa σ).apply_symm_apply ⟨x,hx⟩)
     rw [← hi,QS,(Qe m).apply_symm_apply];rfl
    ·rw [X5 M m σ _ hx]
     by_contra hne
     exact hx (hsupp_sub w.1 w.2 (Finsupp.mem_support_iff.mpr hne))
   exact heq ▸ (ZM M m σ).comp ((Qe m).symm.continuous.comp huMap_cont)
  exact hcont_on.continuousAt (hV_open.mem_nhds hw₀V)
 have hball_comb : ∀ (t : XP M),∃ xstar∈t.1.support,
   (∀ x∈t.1.support,x.1∈mB xstar.1 (2*r xstar)) ∧
   (t.1.sum fun x c=>c•x.1)∈mB xstar.1 (2*r xstar):=fun t=>by
  have hne : t.1.support.Nonempty:=M.nonempty_of_mem t.2.2.2
  obtain ⟨z,hz⟩:=t.2.2.2.2
  obtain ⟨xstar,hxstar_mem,hxstar_max⟩:=Finset.exists_max_image t.1.support r hne
  have hall : ∀ x∈t.1.support,x.1∈mB xstar.1 (2*r xstar):=fun x hx=>by
   rw [mBm]
   have h1 : dist z.1 x.1< r x:=mBm.mp (hz x hx)
   have h2 : dist z.1 xstar.1< r xstar:=mBm.mp (hz xstar hxstar_mem)
   have h3 : r x≤ r xstar:=hxstar_max x hx
   calc dist x.1 xstar.1≤ dist x.1 z.1+dist z.1 xstar.1:=dist_triangle x.1 z.1 xstar.1
    _=dist z.1 x.1+dist z.1 xstar.1:=by rw [dist_comm x.1 z.1]
    _< r x+r xstar:=add_lt_add h1 h2
    _≤ 2*r xstar:=by linarith
  refine ⟨xstar,hxstar_mem,hall,?_⟩
  have hconv : Convex ℝ (mB xstar.1 (2*r xstar)):=convex_ball xstar.1 (2*r xstar)
  exact hconv.sum_mem (fun x _=>t.2.1 x) t.2.2.1 (fun x hx=>hall x hx)
 let ψFun : XP M→ W:=fun t =>
  let h:=hball_comb t
  ⟨t.1.sum fun x c=>c•x.1,hr_ball h.choose h.choose_spec.2.2⟩
 have hψ_cont : Continuous ψFun:=by
  refine cMk ?_ _
  rw [continuous_iff_le_induced]
  refine iSup_le fun ⟨n,σ⟩=>?_
  rw [coinduced_le_iff_le_induced,← continuous_iff_le_induced,continuous_induced_rng]
  change Continuous (fun v : mCB (0 : Fin n→ ℝ) 1=>(ψFun (QG M n σ v)).1)
  have heq : (fun v : mCB (0 : Fin n→ ℝ) 1=>(ψFun (QG M n σ v)).1) =
    fun v=>∑ i : Fin (n+1),(Qe n v).1 i•(Qa σ i).1.1:=by
   funext v
   change (QG M n σ v).1.sum (fun x c=>c•x.1)=_
   have hsub : (QG M n σ v).1.support⊆σ.1:=fun w hw=>by
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hw) (X5 M n σ v hnot)
   rw [Finsupp.sum_of_support_subset (QG M n σ v).1 hsub (fun x c=>c•x.1) (fun _ _=>zero_smul _ _)]
   rw [← Finset.sum_attach σ.1 (fun x=>(QG M n σ v).1 x•x.1),← Finset.univ_eq_attach]
   exact (Fintype.sum_equiv (Qa σ) (fun i=>(Qe n v).1 i•(Qa σ i).1.1)
    (fun x : σ.1=>(QG M n σ v).1 x.1•x.1.1) (fun i=>by rw [QS])).symm
  rw [heq]
  exact continuous_finsetSum _ fun i _ =>
   ((continuous_apply i).comp (cV.comp (Qe n).continuous)).smul cK
 let φ : C(W,XP M):=⟨φFun,hφ_cont⟩
 let ψ : C(XP M,W):=⟨ψFun,hψ_cont⟩
 have hH_mem : ∀ (s : uI) (w : W),
   (1 - (s : ℝ))•(ψ (φ w)).1+(s : ℝ)•w.1∈W:=fun s w=>by
  obtain ⟨xstar,hxstar_mem,_,hψ_ball⟩:=hball_comb (φ w)
  have hw_ball : w.1∈mB xstar.1 (2*r xstar):=by
   have h1 : w.1∈mB xstar.1 (r xstar):=by
    have hx:=Finsupp.mem_support_iff.mp hxstar_mem
    exact hρ_sub xstar (subset_tsupport (ρ xstar) hx)
   exact Metric.ball_subset_ball (by linarith [hr_pos xstar]) h1
  have hconv : Convex ℝ (mB xstar.1 (2*r xstar)):=convex_ball xstar.1 (2*r xstar)
  exact hr_ball xstar (hconv hψ_ball hw_ball (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ)))
 let H : cH (ψ.comp φ) (cId W) :=
  {toFun:=fun p=>⟨(1 - (p.1 : ℝ))•(ψ (φ p.2)).1+(p.1 : ℝ)•p.2.1,hH_mem p.1 p.2⟩
   continuous_toFun:=cMk
    (((cK.sub (cV.comp cF)).smul
     (cV.comp ((ψ.comp φ).continuous.comp cS))).add
     ((cV.comp cF).smul (cV.comp cS))) _
   map_zero_left:=fun w=>by
    apply sEx
    change (1 - (0 : ℝ))•(ψ (φ w)).1+(0 : ℝ)•w.1=(ψ (φ w)).1;simp
   map_one_left:=fun w=>by
    apply sEx
    change (1 - (1 : ℝ))•(ψ (φ w)).1+(1 : ℝ)•w.1=w.1;simp }
 exact ⟨XP M,inferInstance,inferInstance,inferInstance,φ,ψ,⟨H⟩⟩
end
section
variable {L : Type u} [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
omit [T2Space L] in
lemma QF (x : L) : ∃ n : ℕ,x∈Qb L n:=by
 have hx : x∈(sU : Set L):=sUn x
 rw [← Topology.CWComplex.union' (C:=(sU : Set L))] at hx
 rcases sIU.mp hx with ⟨n,hn⟩
 rcases sIU.mp hn with ⟨j,hxj⟩
 exact ⟨n,Q1 le_rfl j hxj⟩
omit [T2Space L] in
lemma Xb (n : ℕ) (e : cwC L n) :
  (cwM L n e).target =
  cwO L n e:=by
 rw [← (cwM L n e).image_source_eq_target,
  cwSE L n e]
 rfl
theorem XB {S : Set L} (hS : IsCompact S) :
  ∃ F : Finset (Σ m : ℕ,cwC L m),
   S⊆⋃ p∈F,cwO L p.1 p.2:=by
 classical
 let P:=Σ m : ℕ,cwC L m
 let I : Set P:={ p | (S∩cwO L p.1 p.2).Nonempty }
 have hI_fin : I.Finite:=by
  by_contra hinf
  have hinf' : I.Infinite:=hinf
  let pick : I→ L:=fun p=>p.2.choose
  have hpick_S : ∀ p : I,pick p∈S:=fun p=>p.2.choose_spec.1
  have hpick_cell : ∀ p : I,pick p∈cwO L p.1.1 p.1.2 :=
   fun p=>p.2.choose_spec.2
  have hpick_inj : Function.Injective pick:=by
   intro p₁ p₂ heq
   by_contra hne
   have hne1 : p₁.1≠p₂.1:=fun h=>hne (sEx h)
   have hdisj:=cwPD L
    (sUn p₁.1) (sUn p₂.1) hne1
   exact sDL.mp hdisj (hpick_cell p₁) (heq ▸ hpick_cell p₂)
  let D : Set L:=Set.range pick
  have hD_sub : D⊆S:=by rintro _ ⟨p,rfl⟩;exact hpick_S p
  have : Infinite I:=hinf'.to_subtype
  have hD_inf : D.Infinite:=Set.infinite_range_of_injective hpick_inj
  have hD_inter_fin : ∀ (A : Set L),A⊆D→ ∀ (m : ℕ) (j : cwC L m),
    (A∩cwK L m j).Finite:=by
   intro A hAD m
   induction m using Nat.strong_induction_on with
   | h m ih =>
    intro j
    obtain ⟨J,hJ⟩:=cwMT L m j
    have hsub : A∩cwK L m j ⊆
      (A∩cwO L m j) ∪
      (⋃ (k : Fin m),⋃ (i : J k.val),A∩cwK L k.val i.val):=by
     rintro x ⟨hxA,⟨v,hv,rfl⟩⟩
     by_cases hball : v∈mB (0 : Fin m→ ℝ) 1
     ·exact Or.inl ⟨hxA,⟨v,hball,rfl⟩⟩
     ·right
      have hsph : v∈mS (0 : Fin m→ ℝ) 1:=by
       rw [mSm]
       rw [mCm] at hv;rw [mBm,not_lt] at hball
       exact le_antisymm hv hball
      have hmem:=hJ hsph
      rcases sIU.mp hmem with ⟨k,hk⟩
      rcases sIU.mp hk with ⟨hkm,hk'⟩
      rcases sIU.mp hk' with ⟨i,hi⟩
      rcases sIU.mp hi with ⟨hiJ,hxk⟩
      exact sIU.mpr ⟨⟨k,hkm⟩,sIU.mpr ⟨⟨i,hiJ⟩,⟨hxA,hxk⟩⟩⟩
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
    ·refine Set.Subsingleton.finite ?_
     rintro x ⟨hxA,hxO⟩ y ⟨hyA,hyO⟩
     obtain ⟨px,rfl⟩:=hAD hxA
     obtain ⟨py,rfl⟩:=hAD hyA
     have hpx : px.1=⟨m,j⟩:=by
      by_contra hne
      have hdisj:=cwPD L
       (sUn px.1) (sUn ⟨m,j⟩) hne
      exact sDL.mp hdisj (hpick_cell px) hxO
     have hpy : py.1=⟨m,j⟩:=by
      by_contra hne
      have hdisj:=cwPD L
       (sUn py.1) (sUn ⟨m,j⟩) hne
      exact sDL.mp hdisj (hpick_cell py) hyO
     exact cA pick (sEx (hpx.trans hpy.symm))
    ·refine Set.finite_iUnion fun k=>?_
     have : Finite (J k.val):=(J k.val).finite_toSet
     exact Set.finite_iUnion fun i=>ih k.val k.isLt i.val
  have hA_closed : ∀ A : Set L,A⊆D→ IsClosed A:=fun A hAD =>
   Topology.CWComplex.closed' (C:=(sU : Set L)) A (Set.subset_univ _) fun m j =>
    (hD_inter_fin A hAD m j).isClosed
  have hD_comp : IsCompact D:=hS.of_isClosed_subset (hA_closed D Set.Subset.rfl) hD_sub
  have hcov : D⊆⋃ y∈D,(D \ {y})ᶜ:=fun y hy =>
   sI2.mpr ⟨y,hy,fun h=>h.2 rfl⟩
  obtain ⟨G,hGD,hGfin,hGcov⟩:=hD_comp.elim_finite_subcover_image
   (fun y _=>(hA_closed (D \ {y}) Set.sdiff_subset).isOpen_compl) hcov
  have hD_sub_G : D⊆G:=fun y hy=>by
   have hyG:=hGcov hy
   rcases sI2.mp hyG with ⟨z,hzG,hyz⟩
   by_cases heq : y=z
   ·exact heq ▸ hzG
   ·exact (hyz ⟨hy,heq⟩).elim
  exact hD_inf (hGfin.subset hD_sub_G)
 refine ⟨hI_fin.toFinset,fun x hxS=>?_⟩
 obtain ⟨n,hxn⟩:=QF (L:=L) x
 rw [Xd] at hxn
 rcases sIU.mp hxn with ⟨m,hm⟩
 rcases sIU.mp hm with ⟨_,hm'⟩
 rcases sIU.mp hm' with ⟨j,hxj⟩
 exact sI2.mpr ⟨⟨m,j⟩,hI_fin.mem_toFinset.mpr ⟨x,hxS,hxj⟩,hxj⟩
theorem Q2r {S : Set L} (hS : IsCompact S) :
  ∃ N : ℕ,S⊆Qb L N:=by
 obtain ⟨F,hF⟩:=XB hS
 refine ⟨F.sup Sigma.fst,fun x hx=>?_⟩
 rcases sI2.mp (hF hx) with ⟨p,hpF,hxp⟩
 exact Q1 (Finset.le_sup (f:=Sigma.fst) hpF) p.2
  (Topology.RelCWComplex.openCell_subset_closedCell (C:=(sU : Set L)) p.1 p.2 hxp)
lemma Zd (N : ℕ) (e : cwC L N) :
  IsOpen ((Subtype.val : Qb L N→ L) ⁻¹' cwO L N e):=by
 rw [← isClosed_compl_iff]
 have hcl : IsClosed (Qb L N \ cwO L N e):=by
  refine Xk _ N Set.sdiff_subset fun m hm j=>?_
  by_cases hlt : m< N
  ·have hdisj : Disjoint (cwO L N e)
     (cwK L m j) :=
    (Qc hlt e).mono_right (Q1 le_rfl j)
   have heq : (Qb L N \ cwO L N e) ∩
     cwK L m j =
     cwK L m j:=by
    ext x;simp only [sIn,Set.mem_sdiff]
    exact ⟨And.right,fun hx=>⟨⟨Q1 hm j hx,
     fun hO=>sDL.mp hdisj hO hx⟩,hx⟩⟩
   rw [heq];exact Topology.RelCWComplex.isClosed_closedCell (C:=(sU : Set L))
  ·have hmeq : m=N:=by omega
   subst hmeq
   by_cases hje : j=e
   ·subst hje
    have hcomp : IsCompact (cwM L m j '' mS (0 : Fin m→ ℝ) 1) :=
     (isCompact_sphere (0 : Fin m→ ℝ) 1).image_of_continuousOn
      ((cwCO L m j).mono sSC)
    have heq : (Qb L m \ cwO L m j) ∩
      cwK L m j =
      cwM L m j '' mS (0 : Fin m→ ℝ) 1:=by
     ext x;simp only [sIn,Set.mem_sdiff]
     constructor
     ·rintro ⟨⟨_,hnotO⟩,⟨v,hv,rfl⟩⟩
      have hv_not : v∉mB (0 : Fin m→ ℝ) 1:=fun hball=>hnotO ⟨v,hball,rfl⟩
      refine ⟨v,?_,rfl⟩
      rw [mSm]
      rw [mCm] at hv;rw [mBm,not_lt] at hv_not
      exact le_antisymm hv hv_not
     ·rintro ⟨v,hv,rfl⟩
      refine ⟨⟨Q1 le_rfl j ⟨v,sSC hv,rfl⟩,?_⟩,
       ⟨v,sSC hv,rfl⟩⟩
      intro hO
      obtain ⟨I,hI⟩:=cwMT L m j
      have hmem:=hI hv
      rcases sIU.mp hmem with ⟨k,hk⟩
      rcases sIU.mp hk with ⟨hkm,hk'⟩
      rcases sIU.mp hk' with ⟨i,hi⟩
      rcases sIU.mp hi with ⟨_,hxk⟩
      exact sDL.mp (Qc hkm j) hO
       (Q1 le_rfl i hxk)
    rw [heq];exact hcomp.isClosed
   ·have heq : (Qb L m \ cwO L m e) ∩
      cwK L m j =
      cwK L m j:=by
     ext x;simp only [sIn,Set.mem_sdiff]
     refine ⟨And.right,fun hx=>⟨⟨Q1 le_rfl j hx,fun hO=>?_⟩,hx⟩⟩
     rcases hx with ⟨v,hv,rfl⟩
     by_cases hball : v∈mB (0 : Fin m→ ℝ) 1
     ·have hdisj:=cwPD L
       (sUn ⟨m,e⟩) (sUn ⟨m,j⟩)
       (fun h=>hje (eq_of_heq ((Sigma.mk.inj_iff (a₁:=m) (a₂:=m)).mp h).2).symm)
      exact sDL.mp hdisj hO ⟨v,hball,rfl⟩
     ·have hsph : v∈mS (0 : Fin m→ ℝ) 1:=by
       rw [mSm]
       rw [mCm] at hv;rw [mBm,not_lt] at hball
       exact le_antisymm hv hball
      obtain ⟨I,hI⟩:=cwMT L m j
      have hmem:=hI hsph
      rcases sIU.mp hmem with ⟨k,hk⟩
      rcases sIU.mp hk with ⟨hkm,hk'⟩
      rcases sIU.mp hk' with ⟨i,hi⟩
      rcases sIU.mp hi with ⟨_,hxk⟩
      exact sDL.mp (Qc hkm e) hO
       (Q1 le_rfl i hxk)
    rw [heq];exact Topology.RelCWComplex.isClosed_closedCell (C:=(sU : Set L))
 have hpre:=hcl.preimage (continuous_subtype_val (p:=fun x : L=>x∈Qb L N))
 convert hpre using 1
 ext x;simp
lemma ZI (N : ℕ) (e : cwC L N)
  {r : ℝ} (hr : r≤ 1) :
  IsClosed (cwM L N e '' mCB (0 : Fin N→ ℝ) r) :=
 ((isCompact_closedBall (0 : Fin N→ ℝ) r).image_of_continuousOn
  ((cwCO L N e).mono (Metric.closedBall_subset_closedBall hr))).isClosed
lemma ZJ (N : ℕ) (e : cwC L N)
  {r : ℝ} (hr : r≤ 1) :
  IsOpen ((Subtype.val : Qb L N→ L) ⁻¹'
   (cwM L N e '' mB (0 : Fin N→ ℝ) r)):=by
 let O : Set (Qb L N):=(Subtype.val : Qb L N→ L) ⁻¹' cwO L N e
 have hO_open : IsOpen O:=Zd N e
 have hsymm_cont : Continuous (fun y : O=>(cwM L N e).symm y.1.1):=by
  have hcs:=cwCS L N e
  rw [cDR] at hcs
  have hmem : ∀ y : O,y.1.1∈(cwM L N e).target:=fun y=>by
   have hy : y.1.1∈cwO L N e:=y.2
   rw [Xb N e];exact hy
  exact hcs.comp (cMk (cV.comp cV) hmem)
 let U0 : Set O:=(fun y : O=>(cwM L N e).symm y.1.1) ⁻¹'
  mB (0 : Fin N→ ℝ) r
 have hU0_open : IsOpen U0:=Metric.isOpen_ball.preimage hsymm_cont
 have himg:=hO_open.isOpenMap_subtype_val U0 hU0_open
 convert himg using 1
 ext y
 simp only [sPe,sIm]
 constructor
 ·rintro ⟨v,hv,hvy⟩
  have hv1 : v∈mB (0 : Fin N→ ℝ) 1:=Metric.ball_subset_ball hr hv
  have hyO : y∈O:=⟨v,hv1,hvy⟩
  refine ⟨⟨y,hyO⟩,?_,rfl⟩
  change (cwM L N e).symm y.1∈mB 0 r
  rw [← hvy,(cwM L N e).left_inv
   (by rw [cwSE L N e];exact hv1)]
  exact hv
 ·rintro ⟨⟨z,hzO⟩,hzU,rfl⟩
  have hzt : z.1∈(cwM L N e).target:=by
   rw [Xb N e];exact hzO
  refine ⟨(cwM L N e).symm z.1,hzU,
   (cwM L N e).right_inv hzt⟩
end
section
def Q42 {k N : ℕ} (pts : Fin (k+1)→ (Fin N→ ℝ)) : Set (Fin N→ ℝ) :=
 {y | ∃ w : Fin (k+1)→ ℝ,(∑ i,w i=1)∧y=∑ i,w i•pts i }
lemma Z6 {k N : ℕ} (hkn : k< N)
  (pts : Fin (k+1)→ (Fin N→ ℝ)) :
  ∃ (ℓ : (Fin N→ ℝ) →ₗ[ℝ] ℝ) (c : ℝ),ℓ≠0∧∀ y∈Q42 pts,ℓ y=c:=by
 classical
 let W : Submodule ℝ (Fin N→ ℝ):=Submodule.span ℝ (Set.range fun i : Fin k=>pts i.succ - pts 0)
 have hW_ne : W≠⊤:=by
  intro htop
  have h1 : Module.finrank ℝ W≤ k:=by
   calc Module.finrank ℝ W
    ≤ (Set.range (fun i : Fin k=>pts i.succ - pts 0)).toFinset.card:=finrank_span_le_card _
    _=(Finset.image (fun i : Fin k=>pts i.succ - pts 0) Finset.univ).card:=by rw [Set.toFinset_range]
    _≤ Finset.univ.card:=Finset.card_image_le
    _=k:=by simp
  have h2 : Module.finrank ℝ W=N:=by
   rw [htop,finrank_top,Module.finrank_fin_fun]
  omega
 obtain ⟨U,hU⟩:=Submodule.exists_isCompl W
 have hU_ne : U≠⊥:=by
  intro hbot
  apply hW_ne
  have htop:=hU.sup_eq_top
  rw [hbot,sup_bot_eq] at htop
  exact htop
 obtain ⟨u,huU,hu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
 have hex_j : ∃ j : Fin N,u j≠0:=by
  by_contra hall;push Not at hall;exact hu0 (funext hall)
 obtain ⟨j,hj⟩:=hex_j
 let ℓ : (Fin N→ ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (U.subtype.comp (Submodule.projectionOnto U W hU.symm))
 have hℓ_ne : ℓ≠0:=by
  intro h0
  have hu_val : ℓ u=u j :=
   cA (fun v : Fin N→ ℝ=>v j)
    (cA Subtype.val (Submodule.projectionOnto_apply_left hU.symm ⟨u,huU⟩))
  rw [h0,LinearMap.zero_apply] at hu_val
  exact hj hu_val.symm
 have hℓ_W : ∀ x∈W,ℓ x=0:=fun x hx =>
  cA (fun v : Fin N→ ℝ=>v j)
   (cA Subtype.val (Submodule.projectionOnto_apply_right hU.symm ⟨x,hx⟩))
 refine ⟨ℓ,ℓ (pts 0),hℓ_ne,?_⟩
 rintro y ⟨w,hw,rfl⟩
 have hdiff : (∑ i : Fin (k+1),w i•pts i) - pts 0∈W:=by
  have h1 : (∑ i : Fin (k+1),w i•pts i) - pts 0 =
    ∑ i : Fin (k+1),w i•(pts i - pts 0):=by
   simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul]
  rw [h1,Fin.sum_univ_succ,sub_self,smul_zero,zero_add]
  exact Submodule.sum_mem W fun i _=>Submodule.smul_mem W _ (Submodule.subset_span ⟨i,rfl⟩)
 have h0:=hℓ_W _ hdiff
 rw [map_sub,sub_eq_zero] at h0
 exact h0
lemma Q03 {N : ℕ}
  (S : Finset ((Fin N→ ℝ) →ₗ[ℝ] ℝ)) (hS : ∀ ℓ∈S,ℓ≠0) :
  ∃ d : Fin N→ ℝ,∀ ℓ∈S,ℓ d≠0:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨0,fun _ h=>(Finset.notMem_empty _ h).elim⟩
 | @insert ℓ T hℓT ih =>
  obtain ⟨d₀,hd₀⟩:=ih fun φ hφ=>hS φ (Finset.mem_insert_of_mem hφ)
  have hℓ0 : ℓ≠0:=hS ℓ (Finset.mem_insert_self ℓ T)
  have hex_e : ∃ e : Fin N→ ℝ,ℓ e≠0:=by
   by_contra hall;push Not at hall;exact hℓ0 (LinearMap.ext hall)
  obtain ⟨e,he⟩:=hex_e
  let bad : Finset ℝ:=insert (-(ℓ d₀) / ℓ e) (T.image fun φ=>-(φ d₀) / φ e)
  have hinf : (sU \ (bad : Set ℝ)).Infinite:=Set.infinite_univ.sdiff bad.finite_toSet
  obtain ⟨t,_,ht_not⟩:=hinf.nonempty
  refine ⟨d₀+t•e,fun φ hφ=>?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  rcases Finset.mem_insert.mp hφ with rfl | hφT
  ·intro hzero
   apply ht_not
   have hteq : t=-(φ d₀) / φ e:=by
    have : t*φ e=-(φ d₀):=by linarith
    exact eq_div_of_mul_eq he this
   exact hteq ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  ·intro hzero
   by_cases hφe : φ e=0
   ·rw [hφe,mul_zero,add_zero] at hzero
    exact hd₀ φ hφT hzero
   ·apply ht_not
    have hteq : t=-(φ d₀) / φ e:=by
     have : t*φ e=-(φ d₀):=by linarith
     exact eq_div_of_mul_eq hφe this
    exact hteq ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (fMI.mpr ⟨φ,hφT,rfl⟩))
theorem Q0l {k N : ℕ} (hkn : k< N) {ε : ℝ} (hε : 0< ε)
  (A : Finset (Fin (k+1)→ (Fin N→ ℝ))) :
  ∃ p₀ : Fin N→ ℝ,‖p₀‖< ε∧∀ pts∈A,p₀∉Q42 pts:=by
 classical
 by_cases hA : A=∅
 ·subst hA;exact ⟨0,by rwa [norm_zero],fun _ h=>(Finset.notMem_empty _ h).elim⟩
 have hfun : ∀ pts : Fin (k+1)→ (Fin N→ ℝ),
   ∃ ℓc : ((Fin N→ ℝ) →ₗ[ℝ] ℝ)×ℝ,ℓc.1≠0∧∀ y∈Q42 pts,ℓc.1 y=ℓc.2:=fun pts=>by
  obtain ⟨ℓ,c,h1,h2⟩:=Z6 hkn pts
  exact ⟨⟨ℓ,c⟩,h1,h2⟩
 choose ℓc hℓ_ne hℓ_aff using hfun
 let S : Finset ((Fin N→ ℝ) →ₗ[ℝ] ℝ):=A.image (fun pts=>(ℓc pts).1)
 obtain ⟨d,hd⟩:=Q03 S fun ℓ hℓ=>by
  obtain ⟨pts,_,rfl⟩:=fMI.mp hℓ;exact hℓ_ne pts
 have hd_ne : d≠0:=by
  intro h0
  obtain ⟨pts,hpts⟩:=Finset.nonempty_iff_ne_empty.mpr hA
  have h1:=hd (ℓc pts).1 (fMI.mpr ⟨pts,hpts,rfl⟩)
  rw [h0,map_zero] at h1;exact h1 rfl
 have hnd : 0< ‖d‖:=norm_pos_iff.mpr hd_ne
 let bad : Finset ℝ:=A.image fun pts=>(ℓc pts).2 / (ℓc pts).1 d
 have hinf : (Set.Ioo (0 : ℝ) (ε / ‖d‖) \ (bad : Set ℝ)).Infinite :=
  (Set.Ioo_infinite (div_pos hε hnd)).sdiff bad.finite_toSet
 obtain ⟨s,⟨hs0,hs1⟩,hs_not⟩:=hinf.nonempty
 refine ⟨s•d,?_,fun pts hpts hp_mem=>?_⟩
 ·rw [norm_smul,rNA,abs_of_pos hs0]
  calc s*‖d‖< (ε / ‖d‖)*‖d‖:=mul_lt_mul_of_pos_right hs1 hnd
   _=ε:=div_mul_cancel₀ _ (ne_of_gt hnd)
 ·have heq:=hℓ_aff pts (s•d) hp_mem
  rw [map_smul,smul_eq_mul] at heq
  have hℓd : (ℓc pts).1 d≠0:=hd (ℓc pts).1 (fMI.mpr ⟨pts,hpts,rfl⟩)
  have hseq : s=(ℓc pts).2 / (ℓc pts).1 d:=eq_div_of_mul_eq hℓd heq
  exact hs_not (hseq ▸ Finset.mem_coe.mpr (fMI.mpr ⟨pts,hpts,rfl⟩))
end
section
def XQ {k : ℕ} (M : ℕ) (x : Fin k→ ℝ) (i : Fin k) : ℝ :=
 (x i+1)*(M : ℝ) / 2
def QR {k : ℕ} (M : ℕ) (a : Fin k→ ℕ) : Fin k→ ℝ :=
 fun i=>-1+2*(a i : ℝ) / (M : ℝ)
def Qq {k : ℕ} {M : ℕ} (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k))
  (r : Fin (k+1)) : Fin k→ ℕ :=
 fun i=>(a i).val+if (π.symm i).val< r.val then 1 else 0
def XR {k : ℕ} (M : ℕ) (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k)) :
  Set (mCB (0 : Fin k→ ℝ) 1) :=
 {x | (∀ i : Fin k,((a i).val : ℝ)≤ XQ M x.1 i∧XQ M x.1 i≤ ((a i).val : ℝ)+1) ∧
  (∀ j₁ j₂ : Fin k,j₁≤ j₂ →
   XQ M x.1 (π j₂) - ((a (π j₂)).val : ℝ)≤ XQ M x.1 (π j₁) - ((a (π j₁)).val : ℝ)) }
lemma Q18 {k : ℕ} (M : ℕ) (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k)) :
  IsClosed (XR M a π):=by
 have hu : ∀ i : Fin k,Continuous (fun x : mCB (0 : Fin k→ ℝ) 1=>XQ M x.1 i):=fun i =>
  ((((continuous_apply i).comp cV).add cK).mul cK).div_const 2
 have hEq : XR M a π =
   (⋂ i : Fin k,{ x : mCB (0 : Fin k→ ℝ) 1 | ((a i).val : ℝ)≤ XQ M x.1 i } ∩
    {x | XQ M x.1 i≤ ((a i).val : ℝ)+1 }) ∩
   (⋂ j₁ : Fin k,⋂ j₂ : Fin k,⋂ (_ : j₁≤ j₂),
    {x | XQ M x.1 (π j₂) - ((a (π j₂)).val : ℝ)≤ XQ M x.1 (π j₁) - ((a (π j₁)).val : ℝ) }):=by
  ext x;simp [XR]
 rw [hEq]
 refine (isClosed_iInter fun i=>(isClosed_le continuous_const (hu i)).inter (isClosed_le (hu i) cK)).inter ?_
 refine isClosed_iInter fun j₁=>isClosed_iInter fun j₂=>isClosed_iInter fun _ =>
  isClosed_le ((hu (π j₂)).sub cK) ((hu (π j₁)).sub cK)
def Qv {k : ℕ} {M : ℕ} (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k))
  (x : Fin k→ ℝ) (r : ℕ) : ℝ :=
 if h0 : r=0 then 1
 else if h : r≤ k then XQ M x (π ⟨r - 1,by omega⟩) - ((a (π ⟨r - 1,by omega⟩)).val : ℝ)
 else 0
def ZY {k : ℕ} {M : ℕ} (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k))
  (x : Fin k→ ℝ) (r : Fin (k+1)) : ℝ :=
 Qv a π x r.val - Qv a π x (r.val+1)
lemma QU {k M : ℕ} {a : Fin k→ Fin M} {π : Equiv.Perm (Fin k)}
  {x : mCB (0 : Fin k→ ℝ) 1} (hx : x∈XR M a π) :
  ∀ {r₁ r₂ : ℕ},r₁≤ r₂→ Qv a π x.1 r₂≤ Qv a π x.1 r₁:=by
 intro r₁ r₂ hle
 dsimp only [Qv]
 by_cases h20 : r₂=0
 ·have h10 : r₁=0:=by omega
  rw [dif_pos h20,dif_pos h10]
 ·rw [dif_neg h20]
  by_cases h2k : r₂≤ k
  ·rw [dif_pos h2k]
   by_cases h10 : r₁=0
   ·rw [dif_pos h10];linarith [(hx.1 (π ⟨r₂ - 1,by omega⟩)).2]
   ·rw [dif_neg h10,dif_pos (by omega : r₁≤ k)]
    exact hx.2 ⟨r₁ - 1,by omega⟩ ⟨r₂ - 1,by omega⟩ (by show r₁ - 1≤ r₂ - 1;omega)
  ·rw [dif_neg h2k]
   by_cases h10 : r₁=0
   ·rw [dif_pos h10];exact zero_le_one
   ·rw [dif_neg h10]
    by_cases h1k : r₁≤ k
    ·rw [dif_pos h1k];linarith [(hx.1 (π ⟨r₁ - 1,by omega⟩)).1]
    ·rw [dif_neg h1k]
lemma Q3g {k M : ℕ} {a : Fin k→ Fin M} {π : Equiv.Perm (Fin k)}
  {x : mCB (0 : Fin k→ ℝ) 1} (hx : x∈XR M a π) (r : Fin (k+1)) :
  0≤ ZY a π x.1 r :=
 sub_nonneg.mpr (QU hx (Nat.le_succ r.val))
lemma Q31 {k M : ℕ} (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k)) (x : Fin k→ ℝ) :
  ∑ r : Fin (k+1),ZY a π x r=1:=by
 have htel : ∀ m : ℕ,∑ r∈Finset.range m,(Qv a π x r - Qv a π x (r+1)) =
   Qv a π x 0 - Qv a π x m:=by
  intro m;induction m with
  | zero=>simp
  | succ m ih=>rw [Finset.sum_range_succ,ih];ring
 have h1 : ∑ r : Fin (k+1),ZY a π x r =
   ∑ r∈Finset.range (k+1),(Qv a π x r - Qv a π x (r+1)):=by
  dsimp only [ZY]
  rw [Fin.sum_univ_eq_sum_range (fun r=>Qv a π x r - Qv a π x (r+1)) (k+1)]
 rw [h1,htel]
 have hy0 : Qv a π x 0=1:=dif_pos rfl
 have hyk : Qv a π x (k+1)=0:=by
  dsimp only [Qv];rw [dif_neg (Nat.succ_ne_zero k),dif_neg (by omega)]
 rw [hy0,hyk,sub_zero]
lemma Q1e {k M : ℕ} {a : Fin k→ Fin M} {π : Equiv.Perm (Fin k)}
  {x : mCB (0 : Fin k→ ℝ) 1} (hx : x∈XR M a π)
  (r : Fin (k+1)) {t : ℝ} (ht1 : Qv a π x.1 (r.val+1)< t) (ht2 : t< Qv a π x.1 r.val)
  (i : Fin k) :
  (Qq a π r i : ℤ)=Int.floor (XQ M x.1 i - t)+1:=by
 let j : Fin k:=π.symm i
 have hπj : π j=i:=π.apply_symm_apply i
 have hyj : Qv a π x.1 (j.val+1)=XQ M x.1 i - ((a i).val : ℝ):=by
  dsimp only [Qv]
  rw [dif_neg (Nat.succ_ne_zero _),dif_pos (by omega)]
  have hfin : (⟨j.val+1 - 1,by omega⟩ : Fin k)=j:=Fin.ext (by simp)
  rw [hfin,hπj]
 have ht_pos : 0< t:=lt_of_le_of_lt (by
  have h0 : Qv a π x.1 (k+1)=0:=by dsimp only [Qv];rw [dif_neg (Nat.succ_ne_zero k),dif_neg (by omega)]
  calc (0 : ℝ)=Qv a π x.1 (k+1):=h0.symm
   _≤ Qv a π x.1 (r.val+1):=QU hx (by omega)) ht1
 have ht_lt1 : t< 1:=lt_of_lt_of_le ht2 (by
  have h1 : Qv a π x.1 0=1:=dif_pos rfl
  calc Qv a π x.1 r.val≤ Qv a π x.1 0:=QU hx (Nat.zero_le _)
   _=1:=h1)
 dsimp only [Qq]
 by_cases hjr : j.val< r.val
 ·rw [if_pos hjr]
  have hge : Qv a π x.1 r.val≤ Qv a π x.1 (j.val+1):=QU hx (by omega)
  have hfl : Int.floor (XQ M x.1 i - t)=((a i).val : ℤ):=by
   rw [Int.floor_eq_iff];push_cast
   exact ⟨by linarith,by linarith [(hx.1 i).2]⟩
  rw [hfl];push_cast;ring
 ·rw [if_neg hjr]
  have hle : Qv a π x.1 (j.val+1)≤ Qv a π x.1 (r.val+1):=QU hx (by omega)
  have hfl : Int.floor (XQ M x.1 i - t)=((a i).val : ℤ) - 1:=by
   rw [Int.floor_eq_iff];push_cast
   exact ⟨by linarith [(hx.1 i).1],by linarith⟩
  rw [hfl];push_cast;ring
def Xp (a b c d : ℝ) : ℝ :=
 max 0 (min b d - max a c)
lemma Q4e {a b e c d : ℝ} (hec : e≤ c) (hcd : c≤ d) :
  Xp a b c d+Xp a b e c=Xp a b e d:=by
 dsimp only [Xp]
 rcases le_total a b with hab | hba
 ·rcases le_total b e with hbe | heb
  ·rw [max_eq_left (by linarith [min_le_left b d,le_max_right a c]),
    max_eq_left (by linarith [min_le_left b c,le_max_right a e]),
    max_eq_left (by linarith [min_le_left b d,le_max_right a e]),add_zero]
  ·rcases le_total b c with hbc | hcb
   ·rw [max_eq_left (by linarith [min_le_left b d,le_max_right a c]),zero_add]
    have hm1 : min b c=b:=min_eq_left hbc
    have hm2 : min b d=b:=min_eq_left (le_trans hbc hcd)
    rw [hm1,hm2]
   ·rcases le_total a c with hac | hca
    ·have hm1 : min b c=c:=min_eq_right hcb
     have hM1 : max a c=c:=max_eq_right hac
     have hM2 : max a e=max a e:=rfl
     have hle1 : 0≤ min b d - c:=by linarith [le_min hcb hcd]
     have hle2 : 0≤ c - max a e:=by linarith [max_le hac hec]
     have hle3 : 0≤ min b d - max a e:=by linarith
     rw [hm1,hM1,max_eq_right hle1,max_eq_right hle2,max_eq_right hle3];ring
    ·have hz2 : max 0 (min b c - max a e)=0 :=
      max_eq_left (by linarith [min_le_right b c,le_max_left a e])
     rw [hz2,add_zero]
     have hM1 : max a c=a:=max_eq_left hca
     have hM2 : max a e=a:=max_eq_left (le_trans hec hca)
     rw [hM1,hM2]
 ·rw [max_eq_left (by linarith [min_le_left b d,le_max_left a c]),
   max_eq_left (by linarith [min_le_left b c,le_max_left a e]),
   max_eq_left (by linarith [min_le_left b d,le_max_left a e]),add_zero]
lemma Q04 {k : ℕ} (y : ℕ→ ℝ) (h0 : y 0=1) (hk : y (k+1)=0)
  (hanti : ∀ {r₁ r₂ : ℕ},r₁≤ r₂→ y r₂≤ y r₁) {a b : ℝ} (ha0 : 0≤ a) (hab : a≤ b) (hb1 : b≤ 1) :
  ∑ r : Fin (k+1),Xp a b (y (r.val+1)) (y r.val)=b - a:=by
 have hind : ∀ m : ℕ,∑ r∈Finset.range m,Xp a b (y (r+1)) (y r) =
   Xp a b (y m) (y 0):=by
  intro m;induction m with
  | zero =>
   simp only [Finset.range_zero,Finset.sum_empty,Xp]
   rw [max_eq_left (by linarith [min_le_right b (y 0),le_max_right a (y 0)])]
  | succ m ih =>
   rw [Finset.sum_range_succ,ih,Q4e (hanti (Nat.le_succ m)) (hanti (Nat.zero_le m))]
 rw [Fin.sum_univ_eq_sum_range (fun r=>Xp a b (y (r+1)) (y r)) (k+1),hind,h0,hk]
 dsimp only [Xp]
 rw [min_eq_left hb1,max_eq_left ha0,max_eq_right (sub_nonneg.mpr hab)]
lemma Q3n {k M N : ℕ} (F : (Fin k→ ℝ)→ (Fin N→ ℝ))
  (a₁ a₂ : Fin k→ Fin M) (π₁ π₂ : Equiv.Perm (Fin k))
  {x : mCB (0 : Fin k→ ℝ) 1}
  (hx₁ : x∈XR M a₁ π₁) (hx₂ : x∈XR M a₂ π₂) :
  ∑ r : Fin (k+1),ZY a₁ π₁ x.1 r•F (QR M (Qq a₁ π₁ r)) =
  ∑ r : Fin (k+1),ZY a₂ π₂ x.1 r•F (QR M (Qq a₂ π₂ r)):=by
 have hy1_0 : Qv a₁ π₁ x.1 0=1:=dif_pos rfl
 have hy1_k : Qv a₁ π₁ x.1 (k+1)=0:=by dsimp only [Qv];rw [dif_neg (Nat.succ_ne_zero k),dif_neg (by omega)]
 have hy2_0 : Qv a₂ π₂ x.1 0=1:=dif_pos rfl
 have hy2_k : Qv a₂ π₂ x.1 (k+1)=0:=by dsimp only [Qv];rw [dif_neg (Nat.succ_ne_zero k),dif_neg (by omega)]
 have h1 : ∑ r₁ : Fin (k+1),ZY a₁ π₁ x.1 r₁•F (QR M (Qq a₁ π₁ r₁)) =
   ∑ r₁ : Fin (k+1),∑ r₂ : Fin (k+1),
    Xp (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val)
     (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val)•F (QR M (Qq a₁ π₁ r₁)):=by
  refine Finset.sum_congr rfl fun r₁ _=>?_
  rw [← Finset.sum_smul]
  congr 1
  exact (Q04 (Qv a₂ π₂ x.1) hy2_0 hy2_k (QU hx₂)
   (calc (0 : ℝ)=Qv a₁ π₁ x.1 (k+1):=hy1_k.symm
    _≤ Qv a₁ π₁ x.1 (r₁.val+1):=QU hx₁ (by omega))
   (QU hx₁ (Nat.le_succ _))
   (calc Qv a₁ π₁ x.1 r₁.val≤ Qv a₁ π₁ x.1 0:=QU hx₁ (Nat.zero_le _)
    _=1:=hy1_0)).symm
 have h2 : ∑ r₂ : Fin (k+1),ZY a₂ π₂ x.1 r₂•F (QR M (Qq a₂ π₂ r₂)) =
   ∑ r₂ : Fin (k+1),∑ r₁ : Fin (k+1),
    Xp (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val)
     (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val)•F (QR M (Qq a₂ π₂ r₂)):=by
  refine Finset.sum_congr rfl fun r₂ _=>?_
  rw [← Finset.sum_smul]
  congr 1
  have hsymm : ∀ r₁ : Fin (k+1),
    Xp (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val)
     (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val) =
    Xp (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val)
     (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val):=fun r₁=>by
   dsimp only [Xp]
   rw [min_comm (Qv a₁ π₁ x.1 r₁.val),max_comm (Qv a₁ π₁ x.1 (r₁.val+1))]
  simp_rw [hsymm]
  exact (Q04 (Qv a₁ π₁ x.1) hy1_0 hy1_k (QU hx₁)
   (calc (0 : ℝ)=Qv a₂ π₂ x.1 (k+1):=hy2_k.symm
    _≤ Qv a₂ π₂ x.1 (r₂.val+1):=QU hx₂ (by omega))
   (QU hx₂ (Nat.le_succ _))
   (calc Qv a₂ π₂ x.1 r₂.val≤ Qv a₂ π₂ x.1 0:=QU hx₂ (Nat.zero_le _)
    _=1:=hy2_0)).symm
 rw [h1,h2,Finset.sum_comm]
 refine Finset.sum_congr rfl fun r₂ _=>Finset.sum_congr rfl fun r₁ _=>?_
 by_cases hpos : 0< Xp (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val)
   (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val)
 ·dsimp only [Xp] at hpos
  have hlt : max (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₂ π₂ x.1 (r₂.val+1)) <
    min (Qv a₁ π₁ x.1 r₁.val) (Qv a₂ π₂ x.1 r₂.val):=by
   by_contra hle;push Not at hle
   rw [max_eq_left (sub_nonpos.mpr hle)] at hpos;exact lt_irrefl 0 hpos
  let t : ℝ:=(max (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₂ π₂ x.1 (r₂.val+1)) +
   min (Qv a₁ π₁ x.1 r₁.val) (Qv a₂ π₂ x.1 r₂.val)) / 2
  have ht_gt : max (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₂ π₂ x.1 (r₂.val+1))< t:=by dsimp only [t];linarith
  have ht_lt : t< min (Qv a₁ π₁ x.1 r₁.val) (Qv a₂ π₂ x.1 r₂.val):=by dsimp only [t];linarith
  have hv_eq : Qq a₁ π₁ r₁=Qq a₂ π₂ r₂:=funext fun i=>by
   have hz1:=Q1e hx₁ r₁ (lt_of_le_of_lt (le_max_left _ _) ht_gt)
    (lt_of_lt_of_le ht_lt (min_le_left _ _)) i
   have hz2:=Q1e hx₂ r₂ (lt_of_le_of_lt (le_max_right _ _) ht_gt)
    (lt_of_lt_of_le ht_lt (min_le_right _ _)) i
   exact Int.ofNat.inj (hz1.trans hz2.symm)
  rw [hv_eq]
 ·have hz : Xp (Qv a₁ π₁ x.1 (r₁.val+1)) (Qv a₁ π₁ x.1 r₁.val)
    (Qv a₂ π₂ x.1 (r₂.val+1)) (Qv a₂ π₂ x.1 r₂.val)=0 :=
   le_antisymm (not_lt.mp hpos) (le_max_left _ _)
  rw [hz,zero_smul,zero_smul]
lemma Q02 {k M : ℕ} (hM : 0< M) (x : mCB (0 : Fin k→ ℝ) 1) :
  ∃ (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k)),x∈XR M a π:=by
 classical
 let a : Fin k→ Fin M:=fun i =>
  ⟨min (M - 1) (Nat.floor (XQ M x.1 i)),by omega⟩
 have ha_bounds : ∀ i : Fin k,((a i).val : ℝ)≤ XQ M x.1 i∧XQ M x.1 i≤ ((a i).val : ℝ)+1:=fun i=>by
  have hxi : |x.1 i|≤ 1:=by
   have h1 : ‖x.1‖≤ 1:=by have h:=mCm.mp x.2;rwa [dZR] at h
   have h2:=norm_le_pi_norm x.1 i
   rw [rNA] at h2;linarith
  have hu_nn : 0≤ XQ M x.1 i:=by
   dsimp only [XQ];have:=(abs_le.mp hxi).1
   exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg M)) (by norm_num)
  have hu_le : XQ M x.1 i≤ (M : ℝ):=by
   dsimp only [XQ];have:=(abs_le.mp hxi).2
   have hM0 : (0 : ℝ)≤ (M : ℝ):=Nat.cast_nonneg M
   nlinarith
  by_cases hlt : Nat.floor (XQ M x.1 i)≤ M - 1
  ·have hval : (a i).val=Nat.floor (XQ M x.1 i):=min_eq_right hlt
   rw [hval]
   exact ⟨Nat.floor_le hu_nn,le_of_lt (Nat.lt_floor_add_one _)⟩
  ·have hval : (a i).val=M - 1:=min_eq_left (by omega)
   rw [hval]
   have hfl_ge : M≤ Nat.floor (XQ M x.1 i):=by omega
   have hgeM : (M : ℝ)≤ XQ M x.1 i:=by
    calc (M : ℝ)≤ (Nat.floor (XQ M x.1 i) : ℝ):=by exact_mod_cast hfl_ge
     _≤ XQ M x.1 i:=Nat.floor_le hu_nn
   have hcast : ((M - 1 : ℕ) : ℝ)+1=(M : ℝ):=by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hM),Nat.cast_one];ring
   exact ⟨by linarith,by linarith⟩
 let f : Fin k→ ℝ:=fun i=>XQ M x.1 i - ((a i).val : ℝ)
 let σ : Equiv.Perm (Fin k):=Tuple.sort (fun i=>OrderDual.toDual (f i))
 refine ⟨a,σ,ha_bounds,fun j₁ j₂ hle=>?_⟩
 exact Tuple.monotone_sort (fun i=>OrderDual.toDual (f i)) hle
def ZW {k M N : ℕ} (hM : 0< M) (F : (Fin k→ ℝ)→ (Fin N→ ℝ))
  (x : mCB (0 : Fin k→ ℝ) 1) : Fin N→ ℝ :=
 let h:=Q02 hM x
 ∑ r : Fin (k+1),ZY h.choose h.choose_spec.choose x.1 r •
  F (QR M (Qq h.choose h.choose_spec.choose r))
lemma ZA {k M N : ℕ} (hM : 0< M) (F : (Fin k→ ℝ)→ (Fin N→ ℝ))
  (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k))
  {x : mCB (0 : Fin k→ ℝ) 1} (hx : x∈XR M a π) :
  ZW hM F x=∑ r : Fin (k+1),ZY a π x.1 r•F (QR M (Qq a π r)) :=
 Q3n F _ a _ π (Q02 hM x).choose_spec.choose_spec hx
lemma Q22 {k M N : ℕ} (hM : 0< M) (F : (Fin k→ ℝ)→ (Fin N→ ℝ)) :
  Continuous (ZW hM F):=by
 classical
 rw [continuous_iff_isClosed]
 intro C hC
 have hcov : ZW hM F ⁻¹' C =
   ⋃ (p : (Fin k→ Fin M)×Equiv.Perm (Fin k)),(ZW hM F ⁻¹' C∩XR M p.1 p.2):=by
  ext x;simp only [sPe,sIU,sIn]
  exact ⟨fun hx=>let ⟨a,π,hmem⟩:=Q02 hM x;⟨⟨a,π⟩,hx,hmem⟩,
   fun ⟨_,hx,_⟩=>hx⟩
 rw [hcov]
 refine isClosed_iUnion_of_finite fun ⟨a,π⟩=>?_
 have hY_cont : ∀ r : ℕ,Continuous (fun x : mCB (0 : Fin k→ ℝ) 1=>Qv a π x.1 r):=fun r=>by
  dsimp only [Qv]
  split_ifs with h0 hk
  ·exact cK
  ·exact (((((continuous_apply _).comp cV).add cK).mul cK).div_const 2).sub cK
  ·exact cK
 have hg_cont : Continuous (fun x : mCB (0 : Fin k→ ℝ) 1 =>
   ∑ r : Fin (k+1),ZY a π x.1 r•F (QR M (Qq a π r))) :=
  continuous_finsetSum _ fun r _=>((hY_cont r.val).sub (hY_cont (r.val+1))).smul cK
 have heq : ZW hM F ⁻¹' C∩XR M a π =
   ((fun x : mCB (0 : Fin k→ ℝ) 1 =>
    ∑ r : Fin (k+1),ZY a π x.1 r•F (QR M (Qq a π r))) ⁻¹' C)∩XR M a π:=by
  ext x;simp only [sIn,sPe]
  exact ⟨fun ⟨h1,h2⟩=>⟨by rwa [← ZA hM F a π h2],h2⟩,
   fun ⟨h1,h2⟩=>⟨by rwa [ZA hM F a π h2],h2⟩⟩
 rw [heq]
 exact (hC.preimage hg_cont).inter (Q18 M a π)
lemma Q0e {k M : ℕ} (hM : 0< M) (a : Fin k→ Fin M)
  (π : Equiv.Perm (Fin k)) (r : Fin (k+1)) :
  QR M (Qq a π r)∈mCB (0 : Fin k→ ℝ) 1:=by
 rw [mCm,dZR,pi_norm_le_iff_of_nonneg zero_le_one]
 intro i
 have hMpos : (0 : ℝ)< (M : ℝ):=Nat.cast_pos.mpr hM
 have hv_le : (Qq a π r i : ℝ)≤ (M : ℝ):=by
  have hnat : Qq a π r i≤ M:=by
   dsimp only [Qq];split_ifs <;> omega
  exact_mod_cast hnat
 have hv_nn : (0 : ℝ)≤ (Qq a π r i : ℝ):=Nat.cast_nonneg _
 rw [rNA,abs_le]
 dsimp only [QR]
 constructor
 ·have : 0≤ 2*(Qq a π r i : ℝ) / (M : ℝ):=div_nonneg (by linarith) (le_of_lt hMpos)
  linarith
 ·have : 2*(Qq a π r i : ℝ) / (M : ℝ)≤ 2:=by
   rw [div_le_iff₀ hMpos];linarith
  linarith
lemma Zf {k M : ℕ} (hM : 0< M) (a : Fin k→ Fin M) (π : Equiv.Perm (Fin k))
  (r : Fin (k+1)) {x : mCB (0 : Fin k→ ℝ) 1} (hx : x∈XR M a π) :
  dist x.1 (QR M (Qq a π r))≤ 2 / (M : ℝ):=by
 have hMpos : (0 : ℝ)< (M : ℝ):=Nat.cast_pos.mpr hM
 rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (div_nonneg (by norm_num) (le_of_lt hMpos))]
 intro i
 rw [rNA,abs_le]
 have h1:=(hx.1 i).1;have h2:=(hx.1 i).2
 have hxi : x.1 i=-1+2*XQ M x.1 i / (M : ℝ):=by
  dsimp only [XQ];field_simp [ne_of_gt hMpos];ring
 have hdiff : x.1 i - QR M (Qq a π r) i =
   2*(XQ M x.1 i - (Qq a π r i : ℝ)) / (M : ℝ):=by
  rw [hxi];dsimp only [QR];ring
 change -(2 / (M : ℝ))≤ x.1 i - QR M (Qq a π r) i∧x.1 i - QR M (Qq a π r) i≤ 2 / (M : ℝ)
 rw [hdiff]
 have hbound : -1≤ XQ M x.1 i - (Qq a π r i : ℝ)∧XQ M x.1 i - (Qq a π r i : ℝ)≤ 1:=by
  dsimp only [Qq];split_ifs <;> push_cast <;> constructor <;> linarith
 constructor
 ·rw [le_div_iff₀ hMpos]
  have : -(2 / (M : ℝ))*(M : ℝ)=-2:=by field_simp [ne_of_gt hMpos]
  linarith
 ·rw [div_le_iff₀ hMpos]
  have : 2 / (M : ℝ)*(M : ℝ)=2:=by field_simp [ne_of_gt hMpos]
  linarith
end
section
variable {L : Type u} [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
lemma Q3e {k N : ℕ} (hkN : k< N)
  (e : cwC L N)
  (f : C(mCB (0 : Fin k→ ℝ) 1,Qb L N)) :
  ∃ (g : C(mCB (0 : Fin k→ ℝ) 1,Qb L N))
   (H : cH f g),
   (∀ t x,(f x).1∉cwM L N e '' mB 0 (5 / 8)→ H (t,x)=f x) ∧
   (∀ x,(g x).1≠cwM L N e 0) ∧
   (∀ x,g x=f x∨(g x).1∈cwO L N e):=by
 classical
 let φ:=cwM L N e
 let V : Set (mCB (0 : Fin k→ ℝ) 1) :=
  f ⁻¹' ((Subtype.val : Qb L N→ L) ⁻¹' (φ '' mB (0 : Fin N→ ℝ) (3 / 4)))
 let K₁ : Set (mCB (0 : Fin k→ ℝ) 1) :=
  f ⁻¹' ((Subtype.val : Qb L N→ L) ⁻¹' (φ '' mCB (0 : Fin N→ ℝ) (5 / 8)))
 have hV_open : IsOpen V:=(ZJ N e (by norm_num : (3 / 4 : ℝ)≤ 1)).preimage f.continuous
 have hK₁_closed : IsClosed K₁ :=
  ((ZI N e (by norm_num : (5 / 8 : ℝ)≤ 1)).preimage cV).preimage f.continuous
 have hK₁_sub_V : K₁⊆V:=by
  rintro x ⟨w,hw,hwx⟩
  exact ⟨w,Metric.closedBall_subset_ball (by norm_num) hw,hwx⟩
 have hO_open : IsOpen ((Subtype.val : Qb L N→ L) ⁻¹' cwO L N e) :=
  Zd N e
 have hsymm_cont : ContinuousOn (fun x : mCB (0 : Fin k→ ℝ) 1=>φ.symm (f x).1) V:=by
  have hcs:=cwCS L N e
  refine hcs.comp (cV.comp f.continuous).continuousOn fun x hx=>?_
  rcases hx with ⟨w,hw,hwx⟩
  rw [← hwx,Xb N e]
  exact ⟨w,Metric.ball_subset_ball (by norm_num) hw,rfl⟩
 have hδ_ex : ∃ δ : ℝ,0< δ ∧
   (∀ x∈K₁,∀ y : mCB (0 : Fin k→ ℝ) 1,dist x.1 y.1< δ→ y∈V) ∧
   (∀ x∈K₁,∀ y z : mCB (0 : Fin k→ ℝ) 1,
    dist x.1 y.1< δ→ dist x.1 z.1< δ→ dist (φ.symm (f y).1) (φ.symm (f z).1)< 1 / 32):=by
  have hloc : ∀ x∈K₁,∃ r : ℝ,0< r ∧
    (∀ y : mCB (0 : Fin k→ ℝ) 1,dist x.1 y.1< 2*r→ y∈V) ∧
    (∀ y : mCB (0 : Fin k→ ℝ) 1,dist x.1 y.1< 2*r →
     dist (φ.symm (f y).1) (φ.symm (f x).1)< 1 / 64):=fun x hx=>by
   have hxV : x∈V:=hK₁_sub_V hx
   obtain ⟨r₁,hr₁,hball₁⟩:=Metric.isOpen_iff.mp hV_open x hxV
   have hcat : ContinuousAt (fun y : mCB (0 : Fin k→ ℝ) 1=>φ.symm (f y).1) x :=
    hsymm_cont.continuousAt (hV_open.mem_nhds hxV)
   obtain ⟨r₂,hr₂,hball₂⟩:=Metric.continuousAt_iff.mp hcat (1 / 64) (by norm_num)
   refine ⟨min r₁ r₂ / 2,half_pos (lt_min hr₁ hr₂),fun y hy=>hball₁ ?_,fun y hy=>hball₂ ?_⟩
   ·change dist y.1 x.1< r₁;rw [dist_comm];exact lt_of_lt_of_le hy (by linarith [min_le_left r₁ r₂])
   ·change dist y.1 x.1< r₂;rw [dist_comm];exact lt_of_lt_of_le hy (by linarith [min_le_right r₁ r₂])
  have : CompactSpace (mCB (0 : Fin k→ ℝ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hK₁_comp : IsCompact K₁:=hK₁_closed.isCompact
  by_cases hKemp : K₁=∅
  ·refine ⟨1,zero_lt_one,fun x hx=>(hKemp ▸ hx).elim,fun x hx=>(hKemp ▸ hx).elim⟩
  ·choose rad hrad_pos hrad_V hrad_osc using fun (x : K₁)=>hloc x.1 x.2
   have hcov : K₁⊆⋃ x : K₁,mB x.1 (rad x):=fun x hx =>
    sIU.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hrad_pos ⟨x,hx⟩)⟩
   obtain ⟨F,hF⟩:=hK₁_comp.elim_finite_subcover (fun x : K₁=>mB x.1 (rad x))
    (fun _=>Metric.isOpen_ball) hcov
   have hF_ne : F.Nonempty:=by
    obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hKemp
    rcases sI2.mp (hF hx) with ⟨c,hcF,_⟩
    exact ⟨c,hcF⟩
   let δ : ℝ:=F.inf' hF_ne rad
   have hδ_pos : 0< δ:=(Finset.lt_inf'_iff hF_ne).mpr fun c _=>hrad_pos c
   refine ⟨δ,hδ_pos,fun x hx y hxy=>?_,fun x hx y z hxy hxz=>?_⟩
   ·rcases sI2.mp (hF hx) with ⟨c,hcF,hxc⟩
    have hδc : δ≤ rad c:=Finset.inf'_le rad hcF
    have hc_x : dist c.1.1 x.1< rad c:=by rw [dist_comm];exact mBm.mp hxc
    exact hrad_V c y (lt_of_le_of_lt (dist_triangle c.1.1 x.1 y.1) (by linarith))
   ·rcases sI2.mp (hF hx) with ⟨c,hcF,hxc⟩
    have hδc : δ≤ rad c:=Finset.inf'_le rad hcF
    have hc_x : dist c.1.1 x.1< rad c:=by rw [dist_comm];exact mBm.mp hxc
    have hyc:=hrad_osc c y (lt_of_le_of_lt (dist_triangle c.1.1 x.1 y.1) (by linarith))
    have hzc:=hrad_osc c z (lt_of_le_of_lt (dist_triangle c.1.1 x.1 z.1) (by linarith))
    calc dist (φ.symm (f y).1) (φ.symm (f z).1)
     ≤ dist (φ.symm (f y).1) (φ.symm (f c.1).1)+dist (φ.symm (f c.1).1) (φ.symm (f z).1):=dist_triangle _ _ _
     _=dist (φ.symm (f y).1) (φ.symm (f c.1).1)+dist (φ.symm (f z).1) (φ.symm (f c.1).1):=by rw [dist_comm (φ.symm (f c.1).1)]
     _< 1 / 64+1 / 64:=add_lt_add hyc hzc
     _=1 / 32:=by norm_num
 obtain ⟨δ,hδ_pos,hδ_V,hδ_osc⟩:=hδ_ex
 let M : ℕ:=Nat.floor (4 / δ)+1
 have hM_pos : 0< M:=Nat.succ_pos _
 have h2M_lt : 2 / (M : ℝ)< δ / 2:=by
  have h1 : 4 / δ< (M : ℝ):=by dsimp only [M];push_cast;exact Nat.lt_floor_add_one (4 / δ)
  have hM_r : (0 : ℝ)< (M : ℝ):=Nat.cast_pos.mpr hM_pos
  rw [div_lt_div_iff₀ hM_r zero_lt_two]
  have:=(div_lt_iff₀ hδ_pos).mp h1;linarith
 let hExt : (Fin k→ ℝ)→ (Fin N→ ℝ):=fun v =>
  if hv : v∈mCB (0 : Fin k→ ℝ) 1 then φ.symm (f ⟨v,hv⟩).1 else 0
 let Lmap : mCB (0 : Fin k→ ℝ) 1→ (Fin N→ ℝ):=ZW hM_pos hExt
 have hL_cont : Continuous Lmap:=Q22 hM_pos hExt
 let A₁ : Finset ((Fin k→ Fin M)×Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun p=>(XR M p.1 p.2∩K₁).Nonempty
 let G : Set (mCB (0 : Fin k→ ℝ) 1):=⋃ p∈A₁,XR M p.1 p.2
 have hG_closed : IsClosed G:=isClosed_biUnion_finset fun p _=>Q18 M p.1 p.2
 have hK₁_sub_G : K₁⊆G:=fun x hx=>by
  obtain ⟨a,π,hmem⟩:=Q02 hM_pos x
  exact sI2.mpr ⟨⟨a,π⟩,fMF.mpr ⟨fMU _,⟨x,hmem,hx⟩⟩,hmem⟩
 have hG_sub_V : G⊆V:=by
  intro x hx
  rcases sI2.mp hx with ⟨⟨a,π⟩,hpA,hxS⟩
  obtain ⟨x₀,hx₀S,hx₀K₁⟩:=(fMF.mp hpA).2
  have hd : dist x₀.1 x.1< δ:=by
   have h1:=Zf hM_pos a π 0 hx₀S
   have h2:=Zf hM_pos a π 0 hxS
   calc dist x₀.1 x.1≤ dist x₀.1 (QR M (Qq a π 0))+dist (QR M (Qq a π 0)) x.1:=dist_triangle _ _ _
    _=dist x₀.1 (QR M (Qq a π 0))+dist x.1 (QR M (Qq a π 0)):=by rw [dist_comm (QR M _)]
    _≤ 2 / (M : ℝ)+2 / (M : ℝ):=add_le_add h1 h2
    _< δ:=by linarith
  exact hδ_V x₀ hx₀K₁ x hd
 have hL_close : ∀ x∈G,‖Lmap x - φ.symm (f x).1‖< 1 / 32:=fun x hx=>by
  rcases sI2.mp hx with ⟨⟨a,π⟩,hpA,hxS⟩
  obtain ⟨x₀,hx₀S,hx₀K₁⟩:=(fMF.mp hpA).2
  have hL_eq:=ZA hM_pos hExt a π hxS
  change ‖ZW hM_pos hExt x - φ.symm (f x).1‖< 1 / 32
  rw [hL_eq]
  have hsum1:=Q31 a π x.1
  have hdiff : (∑ r : Fin (k+1),ZY a π x.1 r•hExt (QR M (Qq a π r))) - φ.symm (f x).1 =
    ∑ r : Fin (k+1),ZY a π x.1 r•(hExt (QR M (Qq a π r)) - φ.symm (f x).1):=by
   simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum1,one_smul]
  rw [hdiff]
  have hterm : ∀ r : Fin (k+1),‖hExt (QR M (Qq a π r)) - φ.symm (f x).1‖< 1 / 32:=fun r=>by
   have hv_mem:=Q0e hM_pos a π r
   have hhe : hExt (QR M (Qq a π r))=φ.symm (f ⟨QR M (Qq a π r),hv_mem⟩).1 :=
    dif_pos hv_mem
   rw [hhe,← dist_eq_norm]
   have hd1 : dist x₀.1 (QR M (Qq a π r))< δ :=
    lt_of_le_of_lt (Zf hM_pos a π r hx₀S) (by linarith)
   have hd2 : dist x₀.1 x.1< δ:=by
    have h1:=Zf hM_pos a π 0 hx₀S
    have h2:=Zf hM_pos a π 0 hxS
    calc dist x₀.1 x.1≤ dist x₀.1 (QR M (Qq a π 0))+dist (QR M (Qq a π 0)) x.1:=dist_triangle _ _ _
     _=dist x₀.1 (QR M (Qq a π 0))+dist x.1 (QR M (Qq a π 0)):=by rw [dist_comm (QR M _)]
     _≤ 2 / (M : ℝ)+2 / (M : ℝ):=add_le_add h1 h2
     _< δ:=by linarith
   exact hδ_osc x₀ hx₀K₁ ⟨QR M (Qq a π r),hv_mem⟩ x hd1 hd2
  have hmax_lt : ∃ B : ℝ,B< 1 / 32∧∀ r : Fin (k+1),‖hExt (QR M (Qq a π r)) - φ.symm (f x).1‖≤ B:=by
   let B:=Finset.univ.sup' Finset.univ_nonempty fun r : Fin (k+1)=>‖hExt (QR M (Qq a π r)) - φ.symm (f x).1‖
   exact ⟨B,(Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun r _=>hterm r,
    fun r=>Finset.le_sup' (fun s=>‖hExt (QR M (Qq a π s)) - φ.symm (f x).1‖) (fMU r)⟩
  obtain ⟨B,hB_lt,hB_le⟩:=hmax_lt
  calc ‖∑ r : Fin (k+1),ZY a π x.1 r•(hExt (QR M (Qq a π r)) - φ.symm (f x).1)‖
   ≤ ∑ r : Fin (k+1),‖ZY a π x.1 r•(hExt (QR M (Qq a π r)) - φ.symm (f x).1)‖:=norm_sum_le _ _
   _=∑ r : Fin (k+1),ZY a π x.1 r*‖hExt (QR M (Qq a π r)) - φ.symm (f x).1‖:=by
     refine Finset.sum_congr rfl fun r _=>?_
     rw [norm_smul,rNA,abs_of_nonneg (Q3g hxS r)]
   _≤ ∑ r : Fin (k+1),ZY a π x.1 r*B :=
     Finset.sum_le_sum fun r _=>mul_le_mul_of_nonneg_left (hB_le r) (Q3g hxS r)
   _=(∑ r : Fin (k+1),ZY a π x.1 r)*B:=(Finset.sum_mul _ _ _).symm
   _=B:=by rw [hsum1,one_mul]
   _< 1 / 32:=hB_lt
 let affFin : Finset (Fin (k+1)→ (Fin N→ ℝ)) :=
  A₁.image fun p=>fun r=>hExt (QR M (Qq p.1 p.2 r))
 obtain ⟨p₀,hp₀_norm,hp₀_not⟩:=Q0l hkN (by norm_num : (0 : ℝ)< 1 / 32) affFin
 have hp₀_not_L : ∀ x∈G,Lmap x≠p₀:=fun x hx heq=>by
  rcases sI2.mp hx with ⟨⟨a,π⟩,hpA,hxS⟩
  have hmem_aff : Lmap x∈Q42 (fun r=>hExt (QR M (Qq a π r))) :=
   ⟨ZY a π x.1,Q31 a π x.1,ZA hM_pos hExt a π hxS⟩
  exact hp₀_not _ (fMI.mpr ⟨⟨a,π⟩,hpA,rfl⟩) (heq ▸ hmem_aff)
 let η : ℝ→ ℝ:=fun r=>(Q0 (8*(5 / 8 - r)) : ℝ)
 have hη_cont : Continuous η :=
  cV.comp (Q3.comp (cK.mul (cK.sub cI)))
 have hη_mem : ∀ r,0≤ η r∧η r≤ 1:=fun r=>(Q0 _).2
 let hDef (t : uI) (x : mCB (0 : Fin k→ ℝ) 1) : Fin N→ ℝ :=
  let s : ℝ:=(t : ℝ)*η ‖φ.symm (f x).1‖
  (1 - s)•φ.symm (f x).1+s•(Lmap x - p₀)
 have hhDef_ball : ∀ t (x : mCB (0 : Fin k→ ℝ) 1),x∈G→ hDef t x∈mB (0 : Fin N→ ℝ) 1:=by
  intro t x hxG
  have hxV : x∈V:=hG_sub_V hxG
  rcases hxV with ⟨w,hw,hwx⟩
  have hsymm_eq : φ.symm (f x).1=w:=by
   rw [← hwx,φ.left_inv (by rw [cwSE L N e];exact Metric.ball_subset_ball (by norm_num) hw)]
  have hnorm_w : ‖φ.symm (f x).1‖< 3 / 4:=by
   rw [hsymm_eq];have h:=mBm.mp hw;rwa [dZR] at h
  have hs_nn : 0≤ (t : ℝ)*η ‖φ.symm (f x).1‖:=mul_nonneg t.2.1 (hη_mem _).1
  have hs_le1 : (t : ℝ)*η ‖φ.symm (f x).1‖≤ 1:=by nlinarith [t.2.1,t.2.2,(hη_mem ‖φ.symm (f x).1‖).1,(hη_mem ‖φ.symm (f x).1‖).2]
  have hdiff : hDef t x - φ.symm (f x).1=((t : ℝ)*η ‖φ.symm (f x).1‖)•((Lmap x - φ.symm (f x).1) - p₀):=by
   dsimp only [hDef];ext i;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have hndiff : ‖hDef t x - φ.symm (f x).1‖< 1 / 16:=by
   rw [hdiff,norm_smul,rNA,abs_of_nonneg hs_nn]
   have h1 : ‖(Lmap x - φ.symm (f x).1) - p₀‖< 1 / 16:=by
    calc ‖(Lmap x - φ.symm (f x).1) - p₀‖≤ ‖Lmap x - φ.symm (f x).1‖+‖p₀‖:=norm_sub_le _ _
     _< 1 / 32+1 / 32:=add_lt_add (hL_close x hxG) hp₀_norm
     _=1 / 16:=by norm_num
   nlinarith [norm_nonneg ((Lmap x - φ.symm (f x).1) - p₀)]
  rw [mBm,dZR]
  calc ‖hDef t x‖=‖(hDef t x - φ.symm (f x).1)+φ.symm (f x).1‖:=by congr 1;abel
   _≤ ‖hDef t x - φ.symm (f x).1‖+‖φ.symm (f x).1‖:=norm_add_le _ _
   _< 1 / 16+3 / 4:=add_lt_add hndiff hnorm_w
   _< 1:=by norm_num
 let HFun (p : uI×mCB (0 : Fin k→ ℝ) 1) : Qb L N :=
  if hx : p.2∈G then
   ⟨φ (hDef p.1 p.2),Q1 le_rfl e ⟨hDef p.1 p.2,bSC (hhDef_ball p.1 p.2 hx),rfl⟩⟩
  else f p.2
 have hH_outside : ∀ t x,(f x).1∉φ '' mB (0 : Fin N→ ℝ) (5 / 8)→ HFun (t,x)=f x:=by
  intro t x hnot
  dsimp only [HFun]
  split_ifs with hxG
  ·have hxV : x∈V:=hG_sub_V hxG
   rcases hxV with ⟨w,hw,hwx⟩
   have hsymm_eq : φ.symm (f x).1=w:=by
    rw [← hwx,φ.left_inv (by rw [cwSE L N e];exact Metric.ball_subset_ball (by norm_num) hw)]
   have hge58 : 5 / 8≤ ‖φ.symm (f x).1‖:=by
    by_contra hlt;push Not at hlt
    apply hnot;refine ⟨w,?_,hwx⟩
    rw [mBm,dZR,← hsymm_eq];exact hlt
   have hη0 : η ‖φ.symm (f x).1‖=0:=by
    change (Q0 (8*(5 / 8 - ‖φ.symm (f x).1‖)) : ℝ)=0
    rw [Q4 (by linarith)];rfl
   have hdef_eq : hDef t x=w:=by
    dsimp only [hDef];rw [hη0,mul_zero,sub_zero,one_smul,zero_smul,add_zero,hsymm_eq]
   apply sEx;change φ (hDef t x)=(f x).1;rw [hdef_eq,hwx]
  ·rfl
 have hH_cont : Continuous HFun:=by
  let S1 : Set (uI×mCB (0 : Fin k→ ℝ) 1):={ p | p.2∈G }
  let S2 : Set (uI×mCB (0 : Fin k→ ℝ) 1) :=
   {p | (f p.2).1∉φ '' mB (0 : Fin N→ ℝ) (5 / 8) }
  have hS1 : IsClosed S1:=hG_closed.preimage cS
  have hS2 : IsClosed S2 :=
   ((ZJ N e (by norm_num : (5 / 8 : ℝ)≤ 1)).preimage f.continuous).isClosed_compl.preimage cS
  have hcov : ∀ p,p∈S1∨p∈S2:=fun p=>by
   by_cases h : (f p.2).1∈φ '' mB (0 : Fin N→ ℝ) (5 / 8)
   ·rcases h with ⟨w,hw,hwx⟩
    exact Or.inl (hK₁_sub_G ⟨w,bSC hw,hwx⟩)
   ·exact Or.inr h
  rw [continuous_iff_isClosed]
  intro C hC
  have hsplit : HFun ⁻¹' C=(HFun ⁻¹' C∩S1)∪(HFun ⁻¹' C∩S2):=by
   ext p;simp only [Set.mem_union,sIn,sPe]
   exact ⟨fun hp=>(hcov p).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
    fun h=>h.elim And.left And.left⟩
  rw [hsplit]
  refine IsClosed.union ?_ ?_
  ·have hc1 : Continuous (fun p : S1=>HFun p.1):=by
    have hsymm_S1 : Continuous (fun p : S1=>φ.symm (f p.1.2).1) :=
     (hsymm_cont.mono hG_sub_V).comp_continuous (cS.comp cV) (fun p=>p.2)
    have hs_S1 : Continuous (fun p : S1=>(p.1.1 : ℝ)*η ‖φ.symm (f p.1.2).1‖) :=
     (cV.comp (cF.comp cV)).mul (hη_cont.comp hsymm_S1.norm)
    have hdef_S1 : Continuous (fun p : S1=>hDef p.1.1 p.1.2) :=
     ((cK.sub hs_S1).smul hsymm_S1).add
      (hs_S1.smul ((hL_cont.comp (cS.comp cV)).sub cK))
    have hmap_S1 : Continuous (fun p : S1 =>
      (⟨φ (hDef p.1.1 p.1.2),Q1 le_rfl e ⟨hDef p.1.1 p.1.2,
       bSC (hhDef_ball p.1.1 p.1.2 p.2),rfl⟩⟩ : Qb L N)) :=
     cMk
      ((cwCO L N e).comp_continuous hdef_S1
       fun p=>bSC (hhDef_ball p.1.1 p.1.2 p.2)) _
    have heq : (fun p : S1=>HFun p.1)=fun p : S1 =>
      ⟨φ (hDef p.1.1 p.1.2),Q1 le_rfl e ⟨hDef p.1.1 p.1.2,
       bSC (hhDef_ball p.1.1 p.1.2 p.2),rfl⟩⟩:=by
     funext p;dsimp only [HFun];rw [dif_pos (show p.1.2∈G from p.2)]
    exact heq ▸ hmap_S1
   have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
   convert himg using 1
   ext p;simp only [sIn,sPe,sIm]
   exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
  ·have hc2 : Continuous (fun p : S2=>HFun p.1):=by
    have heq : (fun p : S2=>HFun p.1)=fun p : S2=>f p.1.2 :=
     funext fun p=>hH_outside p.1.1 p.1.2 p.2
    exact heq ▸ f.continuous.comp (cS.comp cV)
   have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
   convert himg using 1
   ext p;simp only [sIn,sPe,sIm]
   exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
 let g : C(mCB (0 : Fin k→ ℝ) 1,Qb L N) :=
  ⟨fun x=>HFun (1,x),hH_cont.comp (cK.prodMk cI)⟩
 let H : cH f g :=
  {toFun:=HFun
   continuous_toFun:=hH_cont
   map_zero_left:=fun x=>by
    dsimp only [HFun]
    split_ifs with hxG
    ·rcases hG_sub_V hxG with ⟨w,hw,hwx⟩
     have hsymm_eq : φ.symm (f x).1=w:=by
      rw [← hwx,φ.left_inv (by rw [cwSE L N e];exact Metric.ball_subset_ball (by norm_num) hw)]
     apply sEx
     change φ (hDef 0 x)=(f x).1
     dsimp only [hDef]
     have h0 : ((0 : uI) : ℝ)*η ‖φ.symm (f x).1‖=0:=by change (0 : ℝ)*_=0;ring
     rw [h0,sub_zero,one_smul,zero_smul,add_zero,hsymm_eq,hwx]
    ·rfl
   map_one_left:=fun _=>rfl }
 refine ⟨g,H,hH_outside,fun x=>?_,fun x=>?_⟩
 ·by_cases hnot : (f x).1∉φ '' mB (0 : Fin N→ ℝ) (5 / 8)
  ·have hgx : g x=f x:=hH_outside 1 x hnot
   rw [hgx];intro heq
   exact hnot ⟨0,Metric.mem_ball_self (by norm_num),heq.symm⟩
  ·push Not at hnot
   rcases hnot with ⟨w,hw,hwx⟩
   have hxG : x∈G:=hK₁_sub_G ⟨w,bSC hw,hwx⟩
   have hgx_eq : (g x).1=φ (hDef 1 x):=by
    change (HFun (1,x)).1=_;dsimp only [HFun];rw [dif_pos hxG]
   rw [hgx_eq]
   intro heq
   have hdef0 : hDef 1 x=0:=by
    have hinj:=φ.injOn
    rw [cwSE L N e] at hinj
    exact hinj (hhDef_ball 1 x hxG) (Metric.mem_ball_self zero_lt_one) heq
   by_cases hle12 : ‖φ.symm (f x).1‖≤ 1 / 2
   ·have hη1 : η ‖φ.symm (f x).1‖=1:=by
     change (Q0 (8*(5 / 8 - ‖φ.symm (f x).1‖)) : ℝ)=1
     rw [Q2 (by linarith)];rfl
    have h1 : hDef 1 x=Lmap x - p₀:=by
     dsimp only [hDef]
     have hs1 : ((1 : uI) : ℝ)*η ‖φ.symm (f x).1‖=1:=by
      rw [hη1];change (1 : ℝ)*1=1;ring
     rw [hs1,sub_self,zero_smul,zero_add,one_smul]
    rw [h1,sub_eq_zero] at hdef0
    exact hp₀_not_L x hxG hdef0
   ·push Not at hle12
    have hs_nn : 0≤ ((1 : uI) : ℝ)*η ‖φ.symm (f x).1‖:=mul_nonneg zero_le_one (hη_mem _).1
    have hs_le1 : ((1 : uI) : ℝ)*η ‖φ.symm (f x).1‖≤ 1:=by
     change (1 : ℝ)*_≤ 1;linarith [(hη_mem ‖φ.symm (f x).1‖).2]
    have hdiff : hDef 1 x - φ.symm (f x).1 =
      (((1 : uI) : ℝ)*η ‖φ.symm (f x).1‖)•((Lmap x - φ.symm (f x).1) - p₀):=by
     dsimp only [hDef];ext i;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have hndiff : ‖hDef 1 x - φ.symm (f x).1‖< 1 / 16:=by
     rw [hdiff,norm_smul,rNA,abs_of_nonneg hs_nn]
     have h1 : ‖(Lmap x - φ.symm (f x).1) - p₀‖< 1 / 16:=by
      calc ‖(Lmap x - φ.symm (f x).1) - p₀‖≤ ‖Lmap x - φ.symm (f x).1‖+‖p₀‖:=norm_sub_le _ _
       _< 1 / 32+1 / 32:=add_lt_add (hL_close x hxG) hp₀_norm
       _=1 / 16:=by norm_num
     nlinarith [norm_nonneg ((Lmap x - φ.symm (f x).1) - p₀)]
    rw [hdef0,zero_sub,norm_neg] at hndiff
    linarith
 ·change HFun (1,x)=f x∨(HFun (1,x)).1∈_
  dsimp only [HFun]
  split_ifs with hxG
  ·exact Or.inr ⟨hDef 1 x,hhDef_ball 1 x hxG,rfl⟩
  ·exact Or.inl rfl
lemma Q2w {k N : ℕ}
  (e : cwC L N)
  (g : C(mCB (0 : Fin k→ ℝ) 1,Qb L N))
  (havoid : ∀ x,(g x).1≠cwM L N e 0) :
  ∃ (g' : C(mCB (0 : Fin k→ ℝ) 1,Qb L N))
   (H : cH g g'),
   (∀ t x,(g x).1∉cwO L N e→ H (t,x)=g x) ∧
   (∀ x,(g' x).1∉cwO L N e) ∧
   (∀ x (e' : cwC L N),e'≠e →
    (g x).1∉cwO L N e' →
    (g' x).1∉cwO L N e'):=by
 classical
 let φ:=cwM L N e
 have hε_ex : ∃ ε : ℝ,0< ε∧ε< 1 ∧
   ∀ x,(g x).1∉φ '' mB (0 : Fin N→ ℝ) ε:=by
  have : CompactSpace (mCB (0 : Fin k→ ℝ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let U : ℕ→ Set (mCB (0 : Fin k→ ℝ) 1):=fun m =>
   (fun x=>(g x).1) ⁻¹' (φ '' mCB (0 : Fin N→ ℝ) (1 / ((m : ℝ)+2)))ᶜ
  have hU_open : ∀ m,IsOpen (U m):=fun m =>
   (ZI N e (by
    have h2 : (2 : ℝ)≤ (m : ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [div_le_one (by linarith)];linarith)).isOpen_compl.preimage (cV.comp g.continuous)
  have hU_cov : (sU : Set (mCB (0 : Fin k→ ℝ) 1))⊆⋃ m : ℕ,U m:=fun x _=>by
   by_cases hmem : (g x).1∈cwO L N e
   ·rcases hmem with ⟨w,hw,hwx⟩
    have hw0 : w≠0:=fun h0=>havoid x (hwx.symm.trans (cA φ h0))
    have hnw : 0< ‖w‖:=norm_pos_iff.mpr hw0
    obtain ⟨m,hm⟩:=exists_nat_gt (1 / ‖w‖)
    refine sIU.mpr ⟨m,?_⟩
    rintro ⟨w',hw',hww'⟩
    have hw'_ball : w'∈mB (0 : Fin N→ ℝ) 1:=by
     rw [mCm,dZR] at hw'
     rw [mBm,dZR]
     have hlt1 : 1 / ((m : ℝ)+2)< 1:=by
      rw [div_lt_one (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) m]
     linarith
    have hinj:=φ.injOn
    rw [cwSE L N e] at hinj
    have heq : w'=w:=hinj hw'_ball hw (hww'.trans hwx.symm)
    rw [heq,mCm,dZR] at hw'
    have h1 : 1 / ((m : ℝ)+2)< ‖w‖:=by
     rw [div_lt_iff₀ (by positivity)]
     have h2:=(div_lt_iff₀ hnw).mp hm
     nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    linarith
   ·refine sIU.mpr ⟨0,?_⟩
    rintro ⟨w',hw',hww'⟩
    apply hmem
    refine ⟨w',?_,hww'⟩
    rw [mCm,dZR] at hw'
    rw [mBm,dZR]
    norm_num at hw';linarith
  obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let m₀ : ℕ:=F.sup id
  refine ⟨1 / ((m₀ : ℝ)+2),by positivity,by rw [div_lt_one (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) m₀],
   fun x hmem=>?_⟩
  rcases sI2.mp (hF (sUn x)) with ⟨m,hmF,hxm⟩
  have hmm : (m : ℝ)≤ (m₀ : ℝ):=by exact_mod_cast (Finset.le_sup (f:=id) hmF)
  rcases hmem with ⟨w,hw,hwx⟩
  apply hxm
  refine ⟨w,?_,hwx⟩
  rw [mBm,dZR] at hw
  rw [mCm,dZR]
  have hdiv : 1 / ((m₀ : ℝ)+2)≤ 1 / ((m : ℝ)+2) :=
   one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith
 obtain ⟨ε,hε0,hε1,hg_miss⟩:=hε_ex
 let Y : Set (Qb L N):={ y | y.1∉φ '' mB (0 : Fin N→ ℝ) ε }
 let RFun (p : uI×Y) : Qb L N :=
  if hy : p.2.1.1∈cwO L N e then
   let w:=φ.symm p.2.1.1
   let s : ℝ:=(1 - (p.1 : ℝ))+(p.1 : ℝ) / ‖w‖
   ⟨φ (s•w),Q1 le_rfl e ⟨s•w,by
    have hwt : p.2.1.1∈φ.target:=by rw [Xb N e];exact hy
    have hw_ball : w∈mB (0 : Fin N→ ℝ) 1:=by
     have:=φ.map_target hwt;rwa [cwSE L N e] at this
    have hnw_le : ‖w‖≤ 1:=by have h:=mBm.mp hw_ball;rw [dZR] at h;linarith
    have hnw_ge : ε≤ ‖w‖:=by
     by_contra hlt;push Not at hlt
     exact p.2.2 ⟨w,by rwa [mBm,dZR],φ.right_inv hwt⟩
    have hnw_pos : 0< ‖w‖:=lt_of_lt_of_le hε0 hnw_ge
    rw [mCm,dZR,norm_smul,rNA]
    have hs_nn : 0≤ s:=add_nonneg (sub_nonneg.mpr p.1.2.2) (div_nonneg p.1.2.1 (le_of_lt hnw_pos))
    rw [abs_of_nonneg hs_nn,add_mul,div_mul_cancel₀ _ (ne_of_gt hnw_pos)]
    nlinarith [p.1.2.1,p.1.2.2],rfl⟩⟩
  else p.2.1
 have hR_cont : Continuous RFun:=by
  let Y1 : Set Y:={ y | y.1.1∉cwO L N e }
  let Y2 : Set Y:={ y | y.1.1∈cwK L N e }
  have hY1_cl : IsClosed Y1:=(Zd N e).isClosed_compl.preimage cV
  have hY2_cl : IsClosed Y2 :=
   ((Topology.RelCWComplex.isClosed_closedCell (C:=(sU : Set L))).preimage cV).preimage cV
  have hcov : ∀ y : Y,y∈Y1∨y∈Y2:=fun y=>by
   by_cases h : y.1.1∈cwO L N e
   ·exact Or.inr (Topology.RelCWComplex.openCell_subset_closedCell (C:=(sU : Set L)) N e h)
   ·exact Or.inl h
  let curR : Y→ C(uI,Qb L N):=fun y =>
   ⟨fun t=>RFun (t,y),by
    dsimp only [RFun]
    split_ifs with hy
    ·refine cMk ?_ _
     have hwt : y.1.1∈φ.target:=by rw [Xb N e];exact hy
     have hw_ball : φ.symm y.1.1∈mB (0 : Fin N→ ℝ) 1:=by
      have:=φ.map_target hwt;rwa [cwSE L N e] at this
     have hnw_le : ‖φ.symm y.1.1‖≤ 1:=by have h:=mBm.mp hw_ball;rw [dZR] at h;linarith
     have hnw_pos : 0< ‖φ.symm y.1.1‖:=by
      by_contra hle;push Not at hle
      have hw0 : φ.symm y.1.1=0:=norm_le_zero_iff.mp hle
      exact y.2 ⟨0,Metric.mem_ball_self hε0,by rw [← hw0,φ.right_inv hwt]⟩
     exact (cwCO L N e).comp_continuous
      (((cK.sub cV).add (cV.div_const _)).smul cK)
      fun t=>by
       rw [mCm,dZR,norm_smul,rNA]
       have hs_nn : 0≤ (1 - (t : ℝ))+(t : ℝ) / ‖φ.symm y.1.1‖ :=
        add_nonneg (sub_nonneg.mpr t.2.2) (div_nonneg t.2.1 (le_of_lt hnw_pos))
       rw [abs_of_nonneg hs_nn,add_mul,div_mul_cancel₀ _ (ne_of_gt hnw_pos)]
       nlinarith [t.2.1,t.2.2]
    ·exact cK⟩
  have hcurR_cont : Continuous curR:=by
   rw [continuous_iff_isClosed]
   intro C hC
   have hsplit : curR ⁻¹' C=(curR ⁻¹' C∩Y1)∪(curR ⁻¹' C∩Y2):=by
    ext y;simp only [Set.mem_union,sIn,sPe]
    exact ⟨fun hy=>(hcov y).elim (fun h1=>Or.inl ⟨hy,h1⟩) (fun h2=>Or.inr ⟨hy,h2⟩),
     fun h=>h.elim And.left And.left⟩
   rw [hsplit]
   refine IsClosed.union ?_ ?_
   ·have hc1 : Continuous (fun y : Y1=>curR y.1):=by
     have heq : (fun y : Y1=>curR y.1)=fun y : Y1=>ContinuousMap.const uI y.1.1:=by
      funext y;apply ContinuousMap.ext;intro t
      change RFun (t,y.1)=y.1.1;dsimp only [RFun];rw [dif_neg (show y.1.1.1∉_ from y.2)]
     exact heq ▸ (ContinuousMap.curry ⟨fun p : Y1×uI=>p.1.1.1,
      cV.comp (cV.comp cF)⟩).continuous
    have himg:=hY1_cl.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
    convert himg using 1
    ext y;simp only [sIn,sPe,sIm]
    exact ⟨fun ⟨h1,h2⟩=>⟨⟨y,h2⟩,h1,rfl⟩,fun ⟨⟨z,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
   ·let Ann : Set (Fin N→ ℝ):={ v | ε≤ ‖v‖∧‖v‖≤ 1 }
    have hAnn_comp : IsCompact Ann:=by
     have hsub : Ann⊆mCB (0 : Fin N→ ℝ) 1:=fun v hv=>by
      rw [mCm,dZR];exact hv.2
     have hcl : IsClosed Ann :=
      (isClosed_le cK continuous_norm).inter (isClosed_le continuous_norm cK)
     exact (isCompact_closedBall (0 : Fin N→ ℝ) 1).of_isClosed_subset hcl hsub
    have : CompactSpace Ann:=isCompact_iff_compactSpace.mp hAnn_comp
    let π : Ann→ Y2:=fun v =>
     ⟨⟨⟨φ v.1,Q1 le_rfl e ⟨v.1,by rw [mCm,dZR];exact v.2.2,rfl⟩⟩,
      by
       rintro ⟨w,hw,hvw⟩
       have hw_ball : w∈mB (0 : Fin N→ ℝ) 1:=Metric.ball_subset_ball (le_of_lt hε1) hw
       by_cases hv_lt : ‖v.1‖< 1
       ·have hv_ball : v.1∈mB (0 : Fin N→ ℝ) 1:=by rwa [mBm,dZR]
        have hinj:=φ.injOn
        rw [cwSE L N e] at hinj
        have heq : w=v.1:=hinj hw_ball hv_ball hvw
        rw [heq,mBm,dZR] at hw
        linarith [v.2.1]
       ·have hv_sph : v.1∈mS (0 : Fin N→ ℝ) 1:=by
         rw [mSm,dZR];linarith [v.2.2]
        obtain ⟨I,hI⟩:=cwMT L N e
        have hmem:=hI hv_sph
        rcases sIU.mp hmem with ⟨m,hm⟩
        rcases sIU.mp hm with ⟨hmN,hm'⟩
        rcases sIU.mp hm' with ⟨j,hj⟩
        rcases sIU.mp hj with ⟨_,hxj⟩
        exact sDL.mp (Qc hmN e) ⟨w,hw_ball,hvw⟩
         (Q1 le_rfl j hxj)⟩,
      ⟨v.1,by rw [mCm,dZR];exact v.2.2,rfl⟩⟩
    have hπ_cont : Continuous π :=
     cMk (cMk (cMk
      ((cwCO L N e).comp_continuous cV
       fun v=>by rw [mCm,dZR];exact v.2.2) _) _) _
    have hπ_surj : Function.Surjective π:=fun y=>by
     rcases y.2 with ⟨v,hv,hvy⟩
     have hv_le : ‖v‖≤ 1:=by rwa [mCm,dZR] at hv
     have hv_ge : ε≤ ‖v‖:=by
      by_contra hlt;push Not at hlt
      exact y.1.2 ⟨v,by rwa [mBm,dZR],hvy⟩
     exact ⟨⟨v,hv_ge,hv_le⟩,sEx (sEx (sEx hvy))⟩
    have hπ_quot : Topology.IsQuotientMap π :=
     (hπ_cont.isClosedMap).isQuotientMap hπ_cont hπ_surj
    have hc2 : Continuous (fun y : Y2=>curR y.1):=by
     rw [hπ_quot.continuous_iff]
     have hlift : Continuous (fun p : Ann×uI =>
       (⟨φ (((1 - (p.2 : ℝ))+(p.2 : ℝ) / ‖p.1.1‖)•p.1.1),
        Q1 le_rfl e ⟨_,by
         have hpos : 0< ‖p.1.1‖:=lt_of_lt_of_le hε0 p.1.2.1
         rw [mCm,dZR,norm_smul,rNA]
         have hs_nn : 0≤ (1 - (p.2 : ℝ))+(p.2 : ℝ) / ‖p.1.1‖ :=
          add_nonneg (sub_nonneg.mpr p.2.2.2) (div_nonneg p.2.2.1 (le_of_lt hpos))
         rw [abs_of_nonneg hs_nn,add_mul,div_mul_cancel₀ _ (ne_of_gt hpos)]
         nlinarith [p.2.2.1,p.2.2.2,p.1.2.2],rfl⟩⟩ : Qb L N)) :=
      cMk
       ((cwCO L N e).comp_continuous
        (((cK.sub (cV.comp cS)).add
         ((cV.comp cS).div
          ((cV.comp cF).norm)
          fun p=>ne_of_gt (lt_of_lt_of_le hε0 p.1.2.1))).smul
         (cV.comp cF))
        fun p=>by
         have hpos : 0< ‖p.1.1‖:=lt_of_lt_of_le hε0 p.1.2.1
         change (((1 - (p.2 : ℝ))+(p.2 : ℝ) / ‖p.1.1‖)•p.1.1)∈mCB (0 : Fin N→ ℝ) 1
         rw [mCm,dZR,norm_smul,rNA]
         have hs_nn : 0≤ (1 - (p.2 : ℝ))+(p.2 : ℝ) / ‖p.1.1‖ :=
          add_nonneg (sub_nonneg.mpr p.2.2.2) (div_nonneg p.2.2.1 (le_of_lt hpos))
         rw [abs_of_nonneg hs_nn,add_mul,div_mul_cancel₀ _ (ne_of_gt hpos)]
         nlinarith [p.2.2.1,p.2.2.2,p.1.2.2]) _
     have heq : ((fun y : Y2=>curR y.1) ∘ π)=(ContinuousMap.curry ⟨_,hlift⟩):=by
      funext v;ext t
      change (RFun (t,(π v).1)).1=φ (((1 - (t : ℝ))+(t : ℝ) / ‖v.1‖)•v.1)
      dsimp only [RFun]
      by_cases hv_lt : ‖v.1‖< 1
      ·have hv_ball : v.1∈mB (0 : Fin N→ ℝ) 1:=by rwa [mBm,dZR]
       have hyO : (π v).1.1.1∈cwO L N e:=⟨v.1,hv_ball,rfl⟩
       rw [dif_pos hyO]
       have hinv : φ.symm (π v).1.1.1=v.1 :=
        φ.left_inv (by rw [cwSE L N e];exact hv_ball)
       change φ (((1 - (t : ℝ))+(t : ℝ) / ‖φ.symm (π v).1.1.1‖)•φ.symm (π v).1.1.1)=_
       rw [hinv]
      ·have hv1 : ‖v.1‖=1:=le_antisymm v.2.2 (not_lt.mp hv_lt)
       have hv_sph : v.1∈mS (0 : Fin N→ ℝ) 1:=by rwa [mSm,dZR]
       have hnotO : (π v).1.1.1∉cwO L N e:=by
        intro hO
        obtain ⟨I,hI⟩:=cwMT L N e
        have hmem:=hI hv_sph
        rcases sIU.mp hmem with ⟨m,hm⟩
        rcases sIU.mp hm with ⟨hmN,hm'⟩
        rcases sIU.mp hm' with ⟨j,hj⟩
        rcases sIU.mp hj with ⟨_,hxj⟩
        exact sDL.mp (Qc hmN e) hO
         (Q1 le_rfl j hxj)
       rw [dif_neg hnotO]
       change φ v.1=φ (((1 - (t : ℝ))+(t : ℝ) / ‖v.1‖)•v.1)
       rw [hv1,div_one,sub_add_cancel,one_smul]
     exact heq ▸ (ContinuousMap.curry ⟨_,hlift⟩).continuous
    have himg:=hY2_cl.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
    convert himg using 1
    ext y;simp only [sIn,sPe,sIm]
    exact ⟨fun ⟨h1,h2⟩=>⟨⟨y,h2⟩,h1,rfl⟩,fun ⟨⟨z,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
  exact continuous_eval.comp ((hcurR_cont.comp cS).prodMk cF)
 let gY : C(mCB (0 : Fin k→ ℝ) 1,Y):=⟨fun x=>⟨g x,hg_miss x⟩,g.continuous.subtype_mk hg_miss⟩
 let g' : C(mCB (0 : Fin k→ ℝ) 1,Qb L N) :=
  ⟨fun x=>RFun (1,gY x),hR_cont.comp (cK.prodMk gY.continuous)⟩
 let H : cH g g' :=
  {toFun:=fun p=>RFun (p.1,gY p.2)
   continuous_toFun:=hR_cont.comp (cF.prodMk (gY.continuous.comp cS))
   map_zero_left:=fun x=>by
    dsimp only [RFun]
    split_ifs with hy
    ·have hwt : (g x).1∈φ.target:=by rw [Xb N e];exact hy
     apply sEx
     change φ (((1 - (0 : ℝ))+(0 : ℝ) / _)•φ.symm (g x).1)=(g x).1
     rw [sub_zero,zero_div,add_zero,one_smul,φ.right_inv hwt]
    ·rfl
   map_one_left:=fun _=>rfl }
 have hg'_miss : ∀ x,(g' x).1∉cwO L N e:=fun x=>by
  change (RFun (1,gY x)).1∉_
  dsimp only [RFun]
  split_ifs with hy
  ·have hwt : (g x).1∈φ.target:=by rw [Xb N e];exact hy
   have hnw_pos : 0< ‖φ.symm (g x).1‖:=by
    by_contra hle;push Not at hle
    have hw0 : φ.symm (g x).1=0:=norm_le_zero_iff.mp hle
    exact havoid x (by rw [← hw0,φ.right_inv hwt])
   have hsph : (((1 - ((1 : uI) : ℝ))+((1 : uI) : ℝ) / ‖φ.symm (g x).1‖)•φ.symm (g x).1) ∈
     mS (0 : Fin N→ ℝ) 1:=by
    rw [mSm,dZR,norm_smul,rNA]
    have hs : (1 - ((1 : uI) : ℝ))+((1 : uI) : ℝ) / ‖φ.symm (g x).1‖=‖φ.symm (g x).1‖⁻¹:=by
     change (1 - (1 : ℝ))+1 / _=_;simp [one_div]
    rw [hs,abs_of_pos (inv_pos.mpr hnw_pos),inv_mul_cancel₀ (ne_of_gt hnw_pos)]
   obtain ⟨I,hI⟩:=cwMT L N e
   have hmem:=hI hsph
   intro hO
   rcases sIU.mp hmem with ⟨m,hm⟩
   rcases sIU.mp hm with ⟨hmN,hm'⟩
   rcases sIU.mp hm' with ⟨j,hj⟩
   rcases sIU.mp hj with ⟨_,hxj⟩
   exact sDL.mp (Qc hmN e) hO (Q1 le_rfl j hxj)
  ·exact hy
 refine ⟨g',H,fun t x hnot=>by change RFun (t,gY x)=g x;dsimp only [RFun];rw [dif_neg (show (gY x).1.1∉_ from hnot)];rfl,hg'_miss,fun x e' hne hnot'=>?_⟩
 change (RFun (1,gY x)).1∉_
 dsimp only [RFun]
 split_ifs with hy
 ·have hwt : (g x).1∈φ.target:=by rw [Xb N e];exact hy
  have hnw_pos : 0< ‖φ.symm (g x).1‖:=by
   by_contra hle;push Not at hle
   have hw0 : φ.symm (g x).1=0:=norm_le_zero_iff.mp hle
   exact havoid x (by rw [← hw0,φ.right_inv hwt])
  have hsph : (((1 - ((1 : uI) : ℝ))+((1 : uI) : ℝ) / ‖φ.symm (g x).1‖)•φ.symm (g x).1) ∈
    mS (0 : Fin N→ ℝ) 1:=by
   rw [mSm,dZR,norm_smul,rNA]
   have hs : (1 - ((1 : uI) : ℝ))+((1 : uI) : ℝ) / ‖φ.symm (g x).1‖=‖φ.symm (g x).1‖⁻¹:=by
    change (1 - (1 : ℝ))+1 / _=_;simp [one_div]
   rw [hs,abs_of_pos (inv_pos.mpr hnw_pos),inv_mul_cancel₀ (ne_of_gt hnw_pos)]
  obtain ⟨I,hI⟩:=cwMT L N e
  have hmem:=hI hsph
  intro hO
  rcases sIU.mp hmem with ⟨m,hm⟩
  rcases sIU.mp hm with ⟨hmN,hm'⟩
  rcases sIU.mp hm' with ⟨j,hj⟩
  rcases sIU.mp hj with ⟨_,hxj⟩
  exact sDL.mp (Qc hmN e') hO (Q1 le_rfl j hxj)
 ·exact hnot'
lemma Q46 {k n : ℕ} (hkn : k≤ n)
  (f : C(mCB (0 : Fin k→ ℝ) 1,Qb L (n+1)))
  (hbd : ∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ (f v).1∈Qb L n) :
  ∃ (g : C(mCB (0 : Fin k→ ℝ) 1,Qb L (n+1)))
   (H : cH f g),
   (∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H (t,v)=f v) ∧
   (∀ v,(g v).1∈Qb L n):=by
 classical
 have : CompactSpace (mCB (0 : Fin k→ ℝ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
 have hcomp : IsCompact ((Subtype.val ∘ f) '' sU) :=
  isCompact_univ.image (cV.comp f.continuous)
 obtain ⟨F,hF⟩:=XB hcomp
 let E : Finset (cwC L (n+1)) :=
  (F.filter (fun p=>p.1=n+1)).attach.image fun p =>
   cast (cA (cwC L)
    ((Finset.mem_filter (s:=F) (p:=fun q=>q.1=n+1)).mp p.2).2) p.1.2
 have hE_cov : ∀ v (e : cwC L (n+1)),
   (f v).1∈cwO L (n+1) e→ e∈E:=by
  intro v e hve
  rcases sI2.mp (hF ⟨v,sUn v,rfl⟩) with ⟨p,hpF,hvp⟩
  have hpe : p=⟨n+1,e⟩:=by
   by_contra hne
   have hdisj:=cwPD L
    (sUn p) (sUn ⟨n+1,e⟩) hne
   exact sDL.mp hdisj hvp hve
  subst hpe
  refine fMI.mpr ⟨⟨⟨n+1,e⟩,fMF.mpr ⟨hpF,rfl⟩⟩,Finset.mem_attach _ _,rfl⟩
 have hind : ∀ (S : Finset (cwC L (n+1)))
   (f₀ : C(mCB (0 : Fin k→ ℝ) 1,Qb L (n+1))),
   (∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ (f₀ v).1∈Qb L n) →
   (∀ v (e : cwC L (n+1)),
    (f₀ v).1∈cwO L (n+1) e→ e∈S) →
   ∃ (g : C(mCB (0 : Fin k→ ℝ) 1,Qb L (n+1)))
    (H : cH f₀ g),
    (∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H (t,v)=f₀ v) ∧
    (∀ v,(g v).1∈Qb L n):=by
  intro S
  induction S using Finset.induction_on with
  | empty =>
   intro f₀ _ hcov
   refine ⟨f₀,ContinuousMap.Homotopy.refl f₀,fun _ _ _=>rfl,fun v=>?_⟩
   by_contra hnot
   obtain ⟨e,w,hw,hwe⟩:=Qi n (f₀ v) hnot
   exact Finset.notMem_empty e (hcov v e ⟨w,hw,hwe⟩)
  | @insert e T heT ih =>
   intro f₀ hbd₀ hcov₀
   obtain ⟨g₁,H₁,hH₁_out,hg₁_avoid,hg₁_stay⟩:=Q3e (Nat.lt_succ_of_le hkn) e f₀
   obtain ⟨g₂,H₂,hH₂_out,hg₂_miss,hg₂_pres⟩:=Q2w e g₁ hg₁_avoid
   have hH₁_bd : ∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H₁ (t,v)=f₀ v:=by
    intro t v hv
    refine hH₁_out t v fun hmem=>?_
    rcases hmem with ⟨w,hw,hwx⟩
    exact sDL.mp (Qc (Nat.lt_succ_self n) e)
     ⟨w,Metric.ball_subset_ball (by norm_num) hw,hwx⟩ (hbd₀ v hv)
   have hg₁_bd : ∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ g₁ v=f₀ v :=
    fun v hv=>by rw [← H₁.apply_one];exact hH₁_bd 1 v hv
   have hH₂_bd : ∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H₂ (t,v)=g₁ v:=by
    intro t v hv
    refine hH₂_out t v fun hmem=>?_
    rw [hg₁_bd v hv] at hmem
    exact sDL.mp (Qc (Nat.lt_succ_self n) e) hmem (hbd₀ v hv)
   have hg₂_bd : ∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ (g₂ v).1∈Qb L n:=by
    intro v hv
    have : g₂ v=f₀ v:=by rw [← H₂.apply_one,hH₂_bd 1 v hv,hg₁_bd v hv]
    rw [this];exact hbd₀ v hv
   have hg₁_miss_other : ∀ v (e' : cwC L (n+1)),
     e'≠e→ (f₀ v).1∉cwO L (n+1) e' →
     (g₁ v).1∉cwO L (n+1) e':=by
    intro v e' hne hnot' hO'
    rcases hg₁_stay v with hEq | hOe
    ·exact hnot' (hEq ▸ hO')
    ·have hdisj:=cwPD L
      (sUn ⟨n+1,e'⟩) (sUn ⟨n+1,e⟩)
      (fun h=>hne (eq_of_heq ((Sigma.mk.inj_iff (a₁:=n+1) (a₂:=n+1)).mp h).2))
     exact sDL.mp hdisj hO' hOe
   obtain ⟨g,H₃,hH₃_bd,hg_sk⟩:=ih g₂ hg₂_bd fun v e' hO'=>by
    have hne : e'≠e:=fun heq=>hg₂_miss v (heq ▸ hO')
    have hf₀' : (f₀ v).1∈cwO L (n+1) e':=by
     by_contra hnot'
     exact hg₂_pres v e' hne (hg₁_miss_other v e' hne hnot') hO'
    exact (Finset.mem_insert.mp (hcov₀ v e' hf₀')).resolve_left hne
   refine ⟨g,(H₁.trans H₂).trans H₃,fun t v hv=>?_,hg_sk⟩
   simp only [ContinuousMap.Homotopy.trans_apply]
   split_ifs with h1 h2
   ·exact hH₁_bd _ v hv
   ·rw [hH₂_bd _ v hv,hg₁_bd v hv]
   ·rw [hH₃_bd _ v hv,← H₂.apply_one,hH₂_bd 1 v hv,hg₁_bd v hv]
 exact hind E f hbd hE_cov
lemma Q3j (k : ℕ)
  (f : C(mCB (0 : Fin k→ ℝ) 1,L))
  (hbd : ∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ f v∈Qb L k) :
  ∃ (g : C(mCB (0 : Fin k→ ℝ) 1,L))
   (H : cH f g),
   (∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H (t,v)=f v) ∧
   (∀ v,g v∈Qb L k):=by
 have : CompactSpace (mCB (0 : Fin k→ ℝ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
 obtain ⟨N,hN⟩:=Q2r (isCompact_univ.image f.continuous)
 have hind : ∀ d : ℕ,∀ (f₀ : C(mCB (0 : Fin k→ ℝ) 1,L)),
   (∀ v,f₀ v∈Qb L (k+d)) →
   (∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ f₀ v∈Qb L k) →
   ∃ (g : C(mCB (0 : Fin k→ ℝ) 1,L))
    (H : cH f₀ g),
    (∀ t (v : mCB (0 : Fin k→ ℝ) 1),v.1∈mS (0 : Fin k→ ℝ) 1→ H (t,v)=f₀ v) ∧
    (∀ v,g v∈Qb L k):=by
  intro d
  induction d with
  | zero =>
   intro f₀ hf₀ _
   exact ⟨f₀,ContinuousMap.Homotopy.refl f₀,fun _ _ _=>rfl,by simpa using hf₀⟩
  | succ d ih =>
   intro f₀ hf₀ hbd₀
   let f₀' : C(mCB (0 : Fin k→ ℝ) 1,Qb L (k+d+1)) :=
    ⟨fun v=>⟨f₀ v,hf₀ v⟩,f₀.continuous.subtype_mk hf₀⟩
   obtain ⟨g₁',H₁',hH₁'_bd,hg₁'_sk⟩:=Q46 (Nat.le_add_right k d) f₀'
    (fun v hv=>Xh (Nat.le_add_right k d) (hbd₀ v hv))
   let g₁ : C(mCB (0 : Fin k→ ℝ) 1,L):=⟨fun v=>(g₁' v).1,cV.comp g₁'.continuous⟩
   let H₁ : cH f₀ g₁ :=
    {toFun:=fun p=>(H₁' p).1
     continuous_toFun:=cV.comp H₁'.continuous
     map_zero_left:=fun v=>cA Subtype.val (H₁'.apply_zero v)
     map_one_left:=fun v=>cA Subtype.val (H₁'.apply_one v) }
   have hg₁_bd : ∀ v : mCB (0 : Fin k→ ℝ) 1,v.1∈mS (0 : Fin k→ ℝ) 1→ g₁ v∈Qb L k:=by
    intro v hv
    have : g₁ v=f₀ v:=by
     change (g₁' v).1=(f₀' v).1;rw [← H₁'.apply_one,hH₁'_bd 1 v hv]
    rw [this];exact hbd₀ v hv
   obtain ⟨g,H₂,hH₂_bd,hg_sk⟩:=ih g₁ hg₁'_sk hg₁_bd
   refine ⟨g,H₁.trans H₂,fun t v hv=>?_,hg_sk⟩
   simp only [ContinuousMap.Homotopy.trans_apply]
   split_ifs with h1
   ·exact cA Subtype.val (hH₁'_bd _ v hv)
   ·rw [hH₂_bd _ v hv]
    change (g₁' v).1=(f₀' v).1;rw [← H₁'.apply_one,hH₁'_bd 1 v hv]
 exact hind (N - k) f (fun v=>Xh (by omega) (hN ⟨v,sUn v,rfl⟩)) hbd
end
section
def Qw (k : ℕ) :
  C(uI×mCB (0 : Fin k→ ℝ) 1,
   uI×mCB (0 : Fin k→ ℝ) 1) :=
 ⟨fun p =>
  let D : ℝ:=max (2 - (p.1 : ℝ)) (2*‖p.2.1‖)
  have hD_ge : 2 - (p.1 : ℝ)≤ D:=le_max_left _ _
  have hD_pos : 0< D:=by linarith [p.1.2.2]
  have hD_le2 : D≤ 2:=max_le (by linarith [p.1.2.1]) (by
   have h:=mCm.mp p.2.2;rw [dZR] at h;linarith)
  (⟨2 - 2*(2 - (p.1 : ℝ)) / D,
   by
    have : 2*(2 - (p.1 : ℝ)) / D≤ 2:=by rw [div_le_iff₀ hD_pos];linarith
    linarith,
   by
    have h1 : 1≤ 2 / D:=(one_le_div hD_pos).mpr hD_le2
    have h2 : 2 - (p.1 : ℝ)≤ (2 / D)*(2 - (p.1 : ℝ)):=le_mul_of_one_le_left (by linarith [p.1.2.2]) h1
    have h3 : (2 / D)*(2 - (p.1 : ℝ))=2*(2 - (p.1 : ℝ)) / D:=by ring
    linarith [p.1.2.2]⟩,
  ⟨(2 / D)•p.2.1,by
   rw [mCm,dZR,norm_smul,rNA,
    abs_of_pos (div_pos zero_lt_two hD_pos)]
   have hD_v : 2*‖p.2.1‖≤ D:=le_max_right _ _
   calc 2 / D*‖p.2.1‖=(2*‖p.2.1‖) / D:=by ring
    _≤ D / D:=div_le_div_of_nonneg_right hD_v (le_of_lt hD_pos)
    _=1:=div_self (ne_of_gt hD_pos)⟩),
 by
  have hD_cont : Continuous (fun p : uI×mCB (0 : Fin k→ ℝ) 1 =>
    max (2 - (p.1 : ℝ)) (2*‖p.2.1‖)) :=
   (cK.sub (cV.comp cF)).max
    (cK.mul ((cV.comp cS).norm))
  have hD_ne : ∀ p : uI×mCB (0 : Fin k→ ℝ) 1,
    max (2 - (p.1 : ℝ)) (2*‖p.2.1‖)≠0:=fun p =>
   ne_of_gt (lt_of_lt_of_le (by linarith [p.1.2.2] : (0 : ℝ)< 2 - (p.1 : ℝ)) (le_max_left _ _))
  refine cPr (cMk ?_ _) (cMk ?_ _)
  ·exact cK.sub
    ((cK.mul (cK.sub (cV.comp cF))).div hD_cont hD_ne)
  ·exact (cK.div hD_cont hD_ne).smul (cV.comp cS)⟩
lemma Q0k (k : ℕ) (p : uI×mCB (0 : Fin k→ ℝ) 1) :
  (Qw k p).1=0∨(Qw k p).2.1∈mS (0 : Fin k→ ℝ) 1:=by
 by_cases h : 2*‖p.2.1‖≤ 2 - (p.1 : ℝ)
 ·left
  apply sEx
  change 2 - 2*(2 - (p.1 : ℝ)) / max (2 - (p.1 : ℝ)) (2*‖p.2.1‖)=0
  rw [max_eq_left h]
  have hpos : (2 - (p.1 : ℝ))≠0:=by linarith [p.1.2.2]
  field_simp [hpos];ring
 ·right
  push Not at h
  have hpos : 0< 2*‖p.2.1‖:=by linarith [p.1.2.2]
  rw [mSm,dZR]
  change ‖(2 / max (2 - (p.1 : ℝ)) (2*‖p.2.1‖))•p.2.1‖=1
  rw [max_eq_right (le_of_lt h),norm_smul,rNA,abs_of_pos (div_pos zero_lt_two hpos)]
  have hnv : ‖p.2.1‖≠0:=by linarith
  field_simp [hnv]
lemma Q3c (k : ℕ) (v : mCB (0 : Fin k→ ℝ) 1) :
  Qw k (0,v)=(0,v):=by
 have hnv : ‖v.1‖≤ 1:=by have h:=mCm.mp v.2;rwa [dZR] at h
 have hmax : max (2 - ((0 : uI) : ℝ)) (2*‖v.1‖)=2:=by
  change max (2 - (0 : ℝ)) (2*‖v.1‖)=2
  rw [sub_zero,max_eq_left (by linarith)]
 apply Prod.ext
 ·apply sEx
  change 2 - 2*(2 - ((0 : uI) : ℝ)) / max (2 - ((0 : uI) : ℝ)) (2*‖v.1‖)=0
  rw [hmax];change 2 - 2*(2 - (0 : ℝ)) / 2=0;norm_num
 ·apply sEx
  change (2 / max (2 - ((0 : uI) : ℝ)) (2*‖v.1‖))•v.1=v.1
  rw [hmax,div_self two_ne_zero,one_smul]
lemma Q2n (k : ℕ) (t : uI) (v : mCB (0 : Fin k→ ℝ) 1)
  (hv : v.1∈mS (0 : Fin k→ ℝ) 1) :
  Qw k (t,v)=(t,v):=by
 have hnv : ‖v.1‖=1:=by rwa [mSm,dZR] at hv
 have hmax : max (2 - (t : ℝ)) (2*‖v.1‖)=2:=by
  rw [hnv,mul_one,max_eq_right (by linarith [t.2.1])]
 apply Prod.ext
 ·apply sEx
  change 2 - 2*(2 - (t : ℝ)) / max (2 - (t : ℝ)) (2*‖v.1‖)=(t : ℝ)
  rw [hmax];ring
 ·apply sEx
  change (2 / max (2 - (t : ℝ)) (2*‖v.1‖))•v.1=v.1
  rw [hmax,div_self two_ne_zero,one_smul]
lemma Q3y {K Y : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp Y] (n : ℕ) (f : C(Qb K (n+1),Y))
  (Hn : C(uI×Qb K n,Y))
  (hH0 : ∀ x : Qb K n,Hn (0,x)=f (Qh K n x)) :
  ∃ H : C(uI×Qb K (n+1),Y),
   (∀ x,H (0,x)=f x)∧(∀ t (x : Qb K n),H (t,Qh K n x)=Hn (t,x)):=by
 classical
 let cellH (α : cwC K (n+1))
   (p : uI×mCB (0 : Fin (n+1)→ ℝ) 1) : Y :=
  let q:=Qw (n+1) p
  if h0 : q.1=0 then
   f ⟨cwM K (n+1) α q.2.1,
    Q1 le_rfl α ⟨q.2.1,q.2.2,rfl⟩⟩
  else
   Hn (q.1,⟨cwM K (n+1) α q.2.1,
    Xu n α q.2.1 ((Q0k (n+1) p).resolve_left h0)⟩)
 have hcellH_cont : ∀ α,Continuous (cellH α):=fun α=>by
  let S1 : Set (uI×mCB (0 : Fin (n+1)→ ℝ) 1) :=
   {p | (Qw (n+1) p).1=0 }
  let S2 : Set (uI×mCB (0 : Fin (n+1)→ ℝ) 1) :=
   {p | (Qw (n+1) p).2.1∈mS (0 : Fin (n+1)→ ℝ) 1 }
  have hS1 : IsClosed S1:=isClosed_eq (cF.comp (Qw (n+1)).continuous) cK
  have hS2 : IsClosed S2 :=
   (Metric.isClosed_sphere (x:=(0 : Fin (n+1)→ ℝ)) (ε:=1)).preimage
    (cV.comp (cS.comp (Qw (n+1)).continuous))
  rw [continuous_iff_isClosed]
  intro C hC
  have hsplit : cellH α ⁻¹' C=(cellH α ⁻¹' C∩S1)∪(cellH α ⁻¹' C∩S2):=by
   ext p;simp only [Set.mem_union,sIn,sPe]
   exact ⟨fun hp=>(Q0k (n+1) p).elim (fun h1=>Or.inl ⟨hp,h1⟩) (fun h2=>Or.inr ⟨hp,h2⟩),
    fun h=>h.elim And.left And.left⟩
  rw [hsplit]
  refine IsClosed.union ?_ ?_
  ·have hc1 : Continuous (fun p : S1=>cellH α p.1):=by
    have hg1 : Continuous (fun p : S1 =>
      f ⟨cwM K (n+1) α (Qw (n+1) p.1).2.1,
       Q1 le_rfl α ⟨_,(Qw (n+1) p.1).2.2,rfl⟩⟩) :=
     f.continuous.comp (cMk
      ((cwCO K (n+1) α).comp_continuous
       (cV.comp (cS.comp ((Qw (n+1)).continuous.comp cV)))
       fun p=>(Qw (n+1) p.1).2.2) _)
    have heq : (fun p : S1=>cellH α p.1)=fun p : S1 =>
      f ⟨cwM K (n+1) α (Qw (n+1) p.1).2.1,
       Q1 le_rfl α ⟨_,(Qw (n+1) p.1).2.2,rfl⟩⟩:=by
     funext p;dsimp only [cellH];rw [dif_pos (show (Qw (n+1) p.1).1=0 from p.2)]
    exact heq ▸ hg1
   have himg:=hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc1)
   convert himg using 1
   ext p;simp only [sIn,sPe,sIm]
   exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
  ·have hc2 : Continuous (fun p : S2=>cellH α p.1):=by
    have hg2 : Continuous (fun p : S2 =>
      Hn ((Qw (n+1) p.1).1,
       ⟨cwM K (n+1) α (Qw (n+1) p.1).2.1,
        Xu n α _ p.2⟩)) :=
     Hn.continuous.comp ((cF.comp ((Qw (n+1)).continuous.comp cV)).prodMk
      (cMk
       ((cwCO K (n+1) α).comp_continuous
        (cV.comp (cS.comp ((Qw (n+1)).continuous.comp cV)))
        fun p=>(Qw (n+1) p.1).2.2) _))
    have heq : (fun p : S2=>cellH α p.1)=fun p : S2 =>
      Hn ((Qw (n+1) p.1).1,
       ⟨cwM K (n+1) α (Qw (n+1) p.1).2.1,
        Xu n α _ p.2⟩):=by
     funext p;dsimp only [cellH]
     split_ifs with h0
     ·rw [h0,hH0];rfl
     ·rfl
    exact heq ▸ hg2
   have himg:=hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hc2)
   convert himg using 1
   ext p;simp only [sIn,sPe,sIm]
   exact ⟨fun ⟨h1,h2⟩=>⟨⟨p,h2⟩,h1,rfl⟩,fun ⟨⟨q,h1⟩,h2,h3⟩=>h3 ▸ ⟨h2,h1⟩⟩
 let HFun (p : uI×Qb K (n+1)) : Y :=
  if hx : p.2.1∈Qb K n then Hn (p.1,⟨p.2.1,hx⟩)
  else
   let h:=Qi n p.2 hx
   cellH h.choose (p.1,⟨h.choose_spec.choose,bSC h.choose_spec.choose_spec.1⟩)
 have hH_sk : ∀ t (x : Qb K n),HFun (t,Qh K n x)=Hn (t,x):=fun t x=>by
  change (if hx : x.1∈Qb K n then Hn (t,⟨x.1,hx⟩) else _)=Hn (t,x)
  rw [dif_pos x.2]
 have hH_cell : ∀ α t (v : mCB (0 : Fin (n+1)→ ℝ) 1),
   HFun (t,⟨cwM K (n+1) α v.1,
    Q1 le_rfl α ⟨v.1,v.2,rfl⟩⟩)=cellH α (t,v):=by
  intro α t v
  by_cases hlt : v.1∈mB (0 : Fin (n+1)→ ℝ) 1
  ·have hnot : cwM K (n+1) α v.1∉Qb K n:=fun hmem =>
    sDL.mp (Qc (Nat.lt_succ_self n) α) ⟨v.1,hlt,rfl⟩ hmem
   dsimp only [HFun];rw [dif_neg hnot]
   let h:=Qi n ⟨_,Q1 le_rfl α ⟨v.1,v.2,rfl⟩⟩ hnot
   have hα : h.choose=α:=by
    by_contra hne
    have hdisj:=cwPD K
     (sUn ⟨n+1,h.choose⟩) (sUn ⟨n+1,α⟩)
     (fun heq=>hne (eq_of_heq ((Sigma.mk.inj_iff (a₁:=n+1) (a₂:=n+1)).mp heq).2))
    exact sDL.mp hdisj ⟨h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩
     ⟨v.1,hlt,rfl⟩
   have hv : h.choose_spec.choose=v.1:=by
    have hinj:=(cwM K (n+1) α).injOn
    rw [cwSE K (n+1) α] at hinj
    have hm:=h.choose_spec.choose_spec.2
    have hpair : ∀ {α₁ α₂ : cwC K (n+1)} (he : α₁=α₂)
      {w : Fin (n+1)→ ℝ},cwM K (n+1) α₁ w =
       cwM K (n+1) α₂ w:=by rintro _ _ rfl _;rfl
    exact hinj h.choose_spec.choose_spec.1 hlt ((hpair hα).symm.trans hm)
   have hpair2 : ∀ {α₁ α₂ : cwC K (n+1)}
     {v₁ v₂ : mCB (0 : Fin (n+1)→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ cellH α₁ (t,v₁)=cellH α₂ (t,v₂):=by rintro _ _ _ _ rfl rfl;rfl
   exact hpair2 hα (sEx hv)
  ·have hsph : v.1∈mS (0 : Fin (n+1)→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hlt (mBm.mpr h)
    linarith
   have hmem : cwM K (n+1) α v.1∈Qb K n:=Xu n α v.1 hsph
   dsimp only [HFun];rw [dif_pos hmem];dsimp only [cellH]
   have hq:=Q2n (n+1) t v hsph
   have hq1 : (Qw (n+1) (t,v)).1=t:=cA Prod.fst hq
   have hq2 : (Qw (n+1) (t,v)).2=v:=cA Prod.snd hq
   split_ifs with h0
   ·have ht0 : t=0:=hq1.symm.trans h0
    subst ht0;rw [hH0]
    congr 1;apply sEx
    exact cA (fun w : mCB (0 : Fin (n+1)→ ℝ) 1 =>
     cwM K (n+1) α w.1) hq2.symm
   ·congr 1
    exact Prod.ext hq1.symm (sEx (cA (fun w : mCB (0 : Fin (n+1)→ ℝ) 1 =>
     cwM K (n+1) α w.1) hq2.symm))
 have hH_cont : Continuous HFun:=by
  refine Xl (n+1) HFun fun m hm j=>?_
  by_cases hle : m≤ n
  ·have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HFun (p.2,⟨cwM K m j p.1.1,
      Q1 hm j ⟨p.1.1,p.1.2,rfl⟩⟩)) =
     fun p=>Hn (p.2,⟨cwM K m j p.1.1,
      Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩) :=
    funext fun p=>hH_sk p.2 ⟨_,Q1 hle j ⟨p.1.1,p.1.2,rfl⟩⟩
   rw [heq]
   exact Hn.continuous.comp (cS.prodMk (cMk
    ((cDR.mp (cwCO K m j)).comp cF) _))
  ·have hmeq : m=n+1:=by omega
   subst hmeq
   have heq : (fun p : mCB (0 : Fin (n+1)→ ℝ) 1×uI =>
     HFun (p.2,⟨cwM K (n+1) j p.1.1,
      Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩⟩))=fun p=>cellH j (p.2,p.1) :=
    funext fun p=>hH_cell j p.2 p.1
   exact heq ▸ (hcellH_cont j).comp (cS.prodMk cF)
 refine ⟨⟨HFun,hH_cont⟩,fun x=>?_,hH_sk⟩
 by_cases hx : x.1∈Qb K n
 ·have hx' : Qh K n ⟨x.1,hx⟩=x:=sEx rfl
  rw [← hx'];change HFun (0,Qh K n ⟨x.1,hx⟩)=_;rw [hH_sk,hH0]
 ·obtain ⟨α,v,hv,hxv⟩:=Qi n x hx
  have hx' : (⟨cwM K (n+1) α v,
    Q1 le_rfl α ⟨v,bSC hv,rfl⟩⟩ : Qb K (n+1))=x:=sEx hxv
  rw [← hx']
  refine (hH_cell α 0 ⟨v,bSC hv⟩).trans ?_
  dsimp only [cellH]
  have hq:=Q3c (n+1) ⟨v,bSC hv⟩
  rw [dif_pos (cA Prod.fst hq)]
  congr 1;apply sEx
  exact cA (fun w : mCB (0 : Fin (n+1)→ ℝ) 1 =>
   cwM K (n+1) α w.1) (cA Prod.snd hq)
def Q11 {K Y : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp Y] (n : ℕ) (f : C(K,Y)) (Hn : C(uI×Qb K n,Y))
  (hH0 : ∀ x : Qb K n,Hn (0,x)=f x.1) :
  (d : ℕ)→ { Hd : C(uI×Qb K (n+d),Y) // ∀ x : Qb K (n+d),Hd (0,x)=f x.1 }
 | 0=>⟨Hn,hH0⟩
 | d+1 =>
  let prev:=Q11 n f Hn hH0 d
  let f' : C(Qb K (n+d+1),Y):=⟨fun x=>f x.1,f.continuous.comp cV⟩
  let h:=Q3y (n+d) f' prev.1 prev.2
  ⟨h.choose,h.choose_spec.1⟩
lemma Q4c {K Y : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp Y] (n : ℕ) (f : C(K,Y)) (Hn : C(uI×Qb K n,Y))
  (hH0 : ∀ x : Qb K n,Hn (0,x)=f x.1) (d : ℕ) (t : uI) (x : Qb K (n+d)) :
  (Q11 n f Hn hH0 (d+1)).1 (t,Qh K (n+d) x)=(Q11 n f Hn hH0 d).1 (t,x):=by
 dsimp only [Q11]
 exact (Q3y (n+d) ⟨fun y=>f y.1,f.continuous.comp cV⟩
  (Q11 n f Hn hH0 d).1 (Q11 n f Hn hH0 d).2).choose_spec.2 t x
lemma Q4a {K Y : Type u} [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp Y] (n : ℕ) (f : C(K,Y))
  (Hn : C(uI×Qb K n,Y))
  (hH0 : ∀ x : Qb K n,Hn (0,x)=f x.1) :
  ∃ H : C(uI×K,Y),
   (∀ x,H (0,x)=f x)∧(∀ t (x : Qb K n),H (t,x.1)=Hn (t,x)):=by
 classical
 let recH:=Q11 n f Hn hH0
 have hrec_succ : ∀ d t (x : Qb K (n+d)),
   (recH (d+1)).1 (t,Qh K (n+d) x)=(recH d).1 (t,x) :=
  Q4c n f Hn hH0
 have hrec_le : ∀ {d₁ d₂ : ℕ} (hle : d₁≤ d₂) (t : uI) (x : K) (hx : x∈Qb K (n+d₁)),
   (recH d₂).1 (t,⟨x,Xh (Nat.add_le_add_left hle n) hx⟩)=(recH d₁).1 (t,⟨x,hx⟩):=by
  intro d₁ d₂ hle t x hx
  induction hle with
  | refl=>rfl
  | @step k hdk ih =>
   exact (hrec_succ k t ⟨x,Xh (Nat.add_le_add_left hdk n) hx⟩).trans ih
 let HFun (p : uI×K) : Y :=
  let m:=(QF (L:=K) p.2).choose
  (recH (m - n)).1 (p.1,⟨p.2,Xh (by omega) (QF (L:=K) p.2).choose_spec⟩)
 have hH_eq : ∀ d t (x : K) (hx : x∈Qb K (n+d)),HFun (t,x)=(recH d).1 (t,⟨x,hx⟩):=by
  intro d t x hx
  dsimp only [HFun]
  let m:=(QF (L:=K) x).choose
  have hm : x∈Qb K (n+(m - n)):=Xh (by omega) (QF (L:=K) x).choose_spec
  rcases le_total (m - n) d with hle | hge
  ·exact (hrec_le hle t x hm).symm
  ·exact hrec_le hge t x hx
 have hH_cont : Continuous HFun:=by
  refine Zi HFun fun m j=>?_
  let d:=m - n
  have hmn : m≤ n+d:=by dsimp only [d];omega
  have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
    HFun (p.2,cwM K m j p.1.1)) =
    fun p=>(recH d).1 (p.2,⟨cwM K m j p.1.1,
     Q1 hmn j ⟨p.1.1,p.1.2,rfl⟩⟩) :=
   funext fun p=>hH_eq d p.2 _ (Q1 hmn j ⟨p.1.1,p.1.2,rfl⟩)
  rw [heq]
  exact (recH d).1.continuous.comp (cS.prodMk (cMk
   ((cDR.mp (cwCO K m j)).comp cF) _))
 refine ⟨⟨HFun,hH_cont⟩,fun x=>?_,fun t x=>hH_eq 0 t x.1 x.2⟩
 obtain ⟨m,hx⟩:=QF (L:=K) x
 change HFun (0,x)=f x
 rw [hH_eq (m - n) 0 x (Xh (by omega) hx),(recH (m - n)).2]
lemma Zy {K L : Type u}
  [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
  (n : ℕ) (f : C(K,L)) (hf : ∀ m< n,Set.MapsTo f (Qb K m) (Qb L m)) :
  ∃ (g : C(K,L)) (H : cH f g),
   (∀ m≤ n,Set.MapsTo g (Qb K m) (Qb L m)) ∧
   (∀ m< n,∀ t (x : K),x∈Qb K m→ H (t,x)=f x):=by
 classical
 have hcell : ∀ α : cwC K n,
   ∃ (gα : C(mCB (0 : Fin n→ ℝ) 1,L))
    (Hα : cH
     ⟨fun v=>f (cwM K n α v.1),
      f.continuous.comp (cDR.mp (cwCO K n α))⟩ gα),
    (∀ t (v : mCB (0 : Fin n→ ℝ) 1),v.1∈mS (0 : Fin n→ ℝ) 1 →
     Hα (t,v)=f (cwM K n α v.1)) ∧
    (∀ v,gα v∈Qb L n):=fun α=>by
  refine Q3j n _ fun v hv=>?_
  cases n with
  | zero =>
   rw [mSm,dZR] at hv
   have hv0 : ‖v.1‖=0:=by rw [Subsingleton.elim v.1 0,norm_zero]
   linarith
  | succ m =>
   exact Xh (Nat.le_succ m) (hf m (Nat.lt_succ_self m) (Xu m α v.1 hv))
 choose gα Hα hHα_bd hgα_sk using hcell
 let HskFun (p : uI×Qb K n) : L :=
  if hlt : ∃ m< n,p.2.1∈Qb K m then f p.2.1
  else
   let hex : ∃ (α : cwC K n) (v : Fin n→ ℝ),
     v∈mB (0 : Fin n→ ℝ) 1∧cwM K n α v=p.2.1:=by
    have hx : p.2.1∈⋃ m≤ n,⋃ j,cwO K m j :=
     (Xd (K:=K) n) ▸ p.2.2
    rcases sIU.mp hx with ⟨m,hm⟩
    rcases sIU.mp hm with ⟨hmn,hm'⟩
    rcases sIU.mp hm' with ⟨α,⟨v,hv,hxv⟩⟩
    have hmeq : m=n:=by
     by_contra hne
     exact hlt ⟨m,by omega,Q1 le_rfl α ⟨v,bSC hv,hxv⟩⟩
    subst hmeq
    exact ⟨α,v,hv,hxv⟩
   Hα hex.choose (p.1,⟨hex.choose_spec.choose,bSC hex.choose_spec.choose_spec.1⟩)
 have hHsk_lt : ∀ m< n,∀ t (x : Qb K n),x.1∈Qb K m→ HskFun (t,x)=f x.1:=fun m hmn t x hx=>by
  dsimp only [HskFun];rw [dif_pos ⟨m,hmn,hx⟩]
 have hHsk_cell : ∀ α t (v : mCB (0 : Fin n→ ℝ) 1),
   HskFun (t,⟨cwM K n α v.1,
    Q1 le_rfl α ⟨v.1,v.2,rfl⟩⟩)=Hα α (t,v):=by
  intro α t v
  by_cases hv_ball : v.1∈mB (0 : Fin n→ ℝ) 1
  ·have hnot : ¬ ∃ m< n,cwM K n α v.1∈Qb K m:=by
    rintro ⟨m,hmn,hmem⟩
    exact sDL.mp (Qc hmn α) ⟨v.1,hv_ball,rfl⟩ hmem
   dsimp only [HskFun];rw [dif_neg hnot]
   generalize_proofs hex
   have hα_eq : hex.choose=α:=by
    by_contra hne
    have hdisj:=cwPD K
     (sUn ⟨n,hex.choose⟩) (sUn ⟨n,α⟩)
     (fun h=>hne (eq_of_heq ((Sigma.mk.inj_iff (a₁:=n) (a₂:=n)).mp h).2))
    exact sDL.mp hdisj ⟨hex.choose_spec.choose,hex.choose_spec.choose_spec.1,hex.choose_spec.choose_spec.2⟩
     ⟨v.1,hv_ball,rfl⟩
   have hv_eq : hex.choose_spec.choose=v.1:=by
    have hinj:=(cwM K n α).injOn
    rw [cwSE K n α] at hinj
    have hpair : ∀ {α₁ α₂ : cwC K n} (he : α₁=α₂)
      {w : Fin n→ ℝ},cwM K n α₁ w =
       cwM K n α₂ w:=by rintro _ _ rfl _;rfl
    exact hinj hex.choose_spec.choose_spec.1 hv_ball ((hpair hα_eq).symm.trans hex.choose_spec.choose_spec.2)
   have hpair2 : ∀ {α₁ α₂ : cwC K n}
     {v₁ v₂ : mCB (0 : Fin n→ ℝ) 1},
     α₁=α₂→ v₁=v₂→ Hα α₁ (t,v₁)=Hα α₂ (t,v₂):=by rintro _ _ _ _ rfl rfl;rfl
   exact hpair2 hα_eq (sEx hv_eq)
  ·have hsph : v.1∈mS (0 : Fin n→ ℝ) 1:=by
    rw [mSm]
    have h1 : dist v.1 0≤ 1:=mCm.mp v.2
    have h2 : ¬ dist v.1 0< 1:=fun h=>hv_ball (mBm.mpr h)
    linarith
   cases n with
   | zero =>
    rw [mSm,dZR] at hsph
    have : ‖v.1‖=0:=by rw [Subsingleton.elim v.1 0,norm_zero]
    linarith
   | succ m =>
    have hmem:=Xu m α v.1 hsph
    rw [hHsk_lt m (Nat.lt_succ_self m) t _ hmem,hHα_bd α t v hsph]
 have hHsk_cont : Continuous HskFun:=by
  refine Xl n HskFun fun m hmn j=>?_
  by_cases hlt : m< n
  ·have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HskFun (p.2,⟨cwM K m j p.1.1,
      Q1 hmn j ⟨p.1.1,p.1.2,rfl⟩⟩)) =
     fun p=>f (cwM K m j p.1.1) :=
    funext fun p=>hHsk_lt m hlt p.2 _ (Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩)
   rw [heq]
   exact f.continuous.comp ((cDR.mp (cwCO K m j)).comp cF)
  ·have hmeq : m=n:=by omega
   subst hmeq
   have heq : (fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
     HskFun (p.2,⟨cwM K m j p.1.1,
      Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩⟩))=fun p=>Hα j (p.2,p.1) :=
    funext fun p=>hHsk_cell j p.2 p.1
   exact heq ▸ (Hα j).continuous.comp (cS.prodMk cF)
 have hHsk_0 : ∀ x : Qb K n,HskFun (0,x)=f x.1:=fun x=>by
  by_cases hlt : ∃ m< n,x.1∈Qb K m
  ·rcases hlt with ⟨m,hmn,hx⟩;exact hHsk_lt m hmn 0 x hx
  ·have hx : x.1∈⋃ m≤ n,⋃ j,cwO K m j :=
    (Xd (K:=K) n) ▸ x.2
   rcases sIU.mp hx with ⟨m,hm⟩
   rcases sIU.mp hm with ⟨hmn,hm'⟩
   rcases sIU.mp hm' with ⟨α,⟨v,hv,hxv⟩⟩
   have hmeq : m=n:=by
    by_contra hne;exact hlt ⟨m,by omega,Q1 le_rfl α ⟨v,bSC hv,hxv⟩⟩
   subst hmeq
   have hx' : (⟨cwM K m α v,
     Q1 le_rfl α ⟨v,bSC hv,rfl⟩⟩ : Qb K m)=x:=sEx hxv
   rw [← hx',hHsk_cell α 0 ⟨v,bSC hv⟩,(Hα α).apply_zero];rfl
 obtain ⟨Hglob,hHg0,hHg_sk⟩:=Q4a n f ⟨HskFun,hHsk_cont⟩ hHsk_0
 let g : C(K,L):=⟨fun x=>Hglob (1,x),Hglob.continuous.comp (cK.prodMk cI)⟩
 let H : cH f g :=
  {toFun:=Hglob,continuous_toFun:=Hglob.continuous,map_zero_left:=hHg0,map_one_left:=fun _=>rfl }
 refine ⟨g,H,fun m hmn x hx=>?_,fun m hmn t x hx=>?_⟩
 ·by_cases hlt : m< n
  ·have h1 : g x=f x:=by
    change Hglob (1,x)=f x
    have hx' : x∈Qb K n:=Xh hmn hx
    rw [hHg_sk 1 ⟨x,hx'⟩];exact hHsk_lt m hlt 1 ⟨x,hx'⟩ hx
   rw [h1];exact hf m hlt hx
  ·have hmeq : m=n:=by omega
   subst hmeq
   change Hglob (1,x)∈Qb L m
   rw [hHg_sk 1 ⟨x,hx⟩]
   change HskFun (1,⟨x,hx⟩)∈Qb L m
   by_cases hlt' : ∃ r< m,x∈Qb K r
   ·rcases hlt' with ⟨r,hrm,hxr⟩
    rw [hHsk_lt r hrm 1 ⟨x,hx⟩ hxr]
    exact Xh (le_of_lt hrm) (hf r hrm hxr)
   ·have hx':=hx;rw [Xd] at hx'
    rcases sIU.mp hx' with ⟨r,hr⟩
    rcases sIU.mp hr with ⟨hrm,hr'⟩
    rcases sIU.mp hr' with ⟨α,⟨v,hv,hxv⟩⟩
    have hreq : r=m:=by
     by_contra hne;exact hlt' ⟨r,by omega,Q1 le_rfl α ⟨v,bSC hv,hxv⟩⟩
    subst hreq
    have hx'' : (⟨cwM K r α v,
      Q1 le_rfl α ⟨v,bSC hv,rfl⟩⟩ : Qb K r)=⟨x,hx⟩:=sEx hxv
    have hcell1 : HskFun (1,⟨x,hx⟩)=gα α ⟨v,bSC hv⟩:=by
     rw [← hx'']
     exact (hHsk_cell α 1 ⟨v,bSC hv⟩).trans ((Hα α).apply_one _)
    rw [hcell1]
    exact hgα_sk α ⟨v,bSC hv⟩
 ·have hx' : x∈Qb K n:=Xh (le_of_lt hmn) hx
  change Hglob (t,x)=f x
  rw [hHg_sk t ⟨x,hx'⟩];exact hHsk_lt m hmn t ⟨x,hx'⟩ hx
def XJ {K L : Type u}
  [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
  (f : C(K,L)) : (n : ℕ)→ { fn : C(K,L) // ∀ m< n,Set.MapsTo fn (Qb K m) (Qb L m) }
 | 0=>⟨f,fun _ h=>(Nat.not_lt_zero _ h).elim⟩
 | n+1 =>
  let prev:=XJ f n
  let h:=Zy n prev.1 prev.2
  ⟨h.choose,fun m hm=>h.choose_spec.choose_spec.1 m (Nat.le_of_lt_succ hm)⟩
def Q3x {K L : Type u}
  [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
  (f : C(K,L)) (n : ℕ) :
  cH (XJ f n).1 (XJ f (n+1)).1 :=
 (Zy n (XJ f n).1 (XJ f n).2).choose_spec.choose
lemma Q3s {K L : Type u}
  [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
  (f : C(K,L)) (n m : ℕ) (hmn : m< n) (t : uI) (x : K) (hx : x∈Qb K m) :
  Q3x f n (t,x)=(XJ f n).1 x :=
 (Zy n (XJ f n).1 (XJ f n).2).choose_spec.choose_spec.2 m hmn t x hx
theorem Q1x {K L : Type u}
  [tSp K] [T2Space K] [Topology.CWComplex (sU : Set K)]
  [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
  (f : C(K,L)) :
  ∃ g : C(K,L),(∀ n : ℕ,Set.MapsTo g (Qb K n) (Qb L n)) ∧
   Nonempty (cH f g):=by
 classical
 let recF:=XJ f
 let recH:=Q3x f
 have hstat : ∀ (n m : ℕ),m< n→ ∀ t (x : K),x∈Qb K m→ recH n (t,x)=(recF n).1 x :=
  Q3s f
 have hfn_eq : ∀ {m n : ℕ},m< n→ ∀ (x : K),x∈Qb K m→ (recF n).1 x=(recF (m+1)).1 x:=by
  intro m n hmn x hx
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
  induction d with
  | zero=>rfl
  | succ d ih =>
   have h1 : (recF (m+1+d+1)).1 x=recH (m+1+d) (1,x):=((recH (m+1+d)).apply_one x).symm
   change (recF (m+1+d+1)).1 x=(recF (m+1)).1 x
   rw [h1,hstat (m+1+d) m (by omega) 1 x hx,ih (by omega)]
 let a : ℕ→ ℝ:=fun n=>1 - (1 / 2 : ℝ) ^ n
 have ha_mono : ∀ n,a n< a (n+1):=fun n=>by
  dsimp only [a];rw [pow_succ];have : (0 : ℝ)< (1 / 2 : ℝ) ^ n:=by positivity
  linarith
 have ha_lt1 : ∀ n,a n< 1:=fun n=>by
  dsimp only [a];exact sub_lt_self 1 (by positivity)
 have ha_le : ∀ {n₁ n₂},n₁≤ n₂→ a n₁≤ a n₂:=fun {n₁ n₂} hle=>by
  dsimp only [a]
  have : (1 / 2 : ℝ) ^ n₂≤ (1 / 2 : ℝ) ^ n₁:=pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  linarith
 have ht_slot : ∀ t : uI,(t : ℝ)< 1→ ∃ n : ℕ,a n≤ (t : ℝ)∧(t : ℝ)< a (n+1):=by
  intro t ht
  have hpos : 0< 1 - (t : ℝ):=by linarith
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ)< 1)
  have hex : ∃ n : ℕ,(t : ℝ)< a (n+1):=⟨N,by dsimp only [a];rw [pow_succ];linarith⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases hfn : Nat.find hex with
  | zero=>dsimp only [a];rw [pow_zero,sub_self];exact t.2.1
  | succ k =>
   have hnot:=Nat.find_min hex (m:=k) (by omega)
   exact not_lt.mp hnot
 let gFun (x : K) : L :=
  let m:=(QF (L:=K) x).choose
  (recF (m+1)).1 x
 have hgFun_eq : ∀ (m : ℕ) (x : K),x∈Qb K m→ gFun x=(recF (m+1)).1 x:=by
  intro m x hx
  dsimp only [gFun]
  let m₀:=(QF (L:=K) x).choose
  have hm₀ : x∈Qb K m₀:=(QF (L:=K) x).choose_spec
  rcases le_total m₀ m with hle | hge
  ·by_cases heq : m₀=m
   ·subst heq;rfl
   ·exact (hfn_eq (by omega : m₀< m+1) x hm₀).symm
  ·by_cases heq : m=m₀
   ·subst heq;rfl
   ·exact hfn_eq (by omega : m< m₀+1) x hx
 let HFun (p : uI×K) : L :=
  if ht : (p.1 : ℝ)< 1 then
   let n:=(ht_slot p.1 ht).choose
   recH n (Q0 ((2 : ℝ) ^ (n+1)*((p.1 : ℝ) - a n)),p.2)
  else gFun p.2
 have hH_on_slot : ∀ (n : ℕ) (t : uI) (x : K),a n≤ (t : ℝ)→ (t : ℝ)≤ a (n+1) →
   HFun (t,x)=recH n (Q0 ((2 : ℝ) ^ (n+1)*((t : ℝ) - a n)),x):=by
  intro n t x ht1 ht2
  have ht_lt1 : (t : ℝ)< 1:=lt_of_le_of_lt ht2 (ha_lt1 (n+1))
  dsimp only [HFun];rw [dif_pos ht_lt1]
  set n':=(ht_slot t ht_lt1).choose
  have hn'1 : a n'≤ (t : ℝ):=(ht_slot t ht_lt1).choose_spec.1
  have hn'2 : (t : ℝ)< a (n'+1):=(ht_slot t ht_lt1).choose_spec.2
  by_cases hlt : (t : ℝ)< a (n+1)
  ·have hneq : n'=n:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    ·have : a (n'+1)≤ a n:=ha_le (Nat.succ_le_of_lt h1);linarith
    ·have : a (n+1)≤ a n':=ha_le (Nat.succ_le_of_lt h2);linarith
   rw [hneq]
  ·have hteq : (t : ℝ)=a (n+1):=le_antisymm ht2 (not_lt.mp hlt)
   have hneq : n'=n+1:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    ·have : a (n'+1)≤ a (n+1):=ha_le (Nat.succ_le_of_lt h1);linarith
    ·have : a (n+2)≤ a n':=ha_le (Nat.succ_le_of_lt h2)
     have:=ha_mono (n+1);linarith
   rw [hneq]
   have hcl0 : Q0 ((2 : ℝ) ^ (n+1+1)*((t : ℝ) - a (n+1)))=0 :=
    Q4 (by rw [hteq,sub_self,mul_zero])
   have hcl1 : Q0 ((2 : ℝ) ^ (n+1)*((t : ℝ) - a n))=1:=by
    apply Q2
    rw [hteq];dsimp only [a]
    have hcalc : (2 : ℝ) ^ (n+1)*(1 - (1 / 2 : ℝ) ^ (n+1) - (1 - (1 / 2 : ℝ) ^ n))=1:=by
     rw [pow_succ (1 / 2 : ℝ) n]
     have h1 : 1 - (1 / 2 : ℝ) ^ n*(1 / 2) - (1 - (1 / 2 : ℝ) ^ n)=(1 / 2 : ℝ) ^ (n+1):=by
      rw [pow_succ];ring
     rw [h1,← mul_pow];norm_num
    linarith
   rw [hcl0,hcl1,(recH (n+1)).apply_zero,(recH n).apply_one]
 have hH_tail : ∀ (m : ℕ) (t : uI) (x : K),x∈Qb K m→ a (m+1)≤ (t : ℝ) →
   HFun (t,x)=gFun x:=by
  intro m t x hx ht
  dsimp only [HFun]
  split_ifs with ht1
  ·let n:=(ht_slot t ht1).choose
   have hn2 : (t : ℝ)< a (n+1):=(ht_slot t ht1).choose_spec.2
   have hmn : m< n:=by
    by_contra hle;push Not at hle
    have : a (n+1)≤ a (m+1):=ha_le (Nat.succ_le_succ hle)
    linarith
   rw [hstat n m hmn _ x hx,hfn_eq hmn x hx,hgFun_eq m x hx]
  ·rfl
 have hH_cont : Continuous HFun:=by
  refine Zi HFun fun m j=>?_
  let Fp (p : mCB (0 : Fin m→ ℝ) 1×uI) : L :=
   HFun (p.2,cwM K m j p.1.1)
  rw [continuous_iff_isClosed]
  intro C hC
  let Sl (r : Fin (m+1)) : Set (mCB (0 : Fin m→ ℝ) 1×uI) :=
   {p | a r.val≤ (p.2 : ℝ)∧(p.2 : ℝ)≤ a (r.val+1) }
  let Tail : Set (mCB (0 : Fin m→ ℝ) 1×uI) :=
   {p | a (m+1)≤ (p.2 : ℝ) }
  have hcov : Fp ⁻¹' C=(Fp ⁻¹' C∩Tail)∪⋃ r : Fin (m+1),(Fp ⁻¹' C∩Sl r):=by
   ext p;simp only [Set.mem_union,sIn,sPe,sIU]
   constructor
   ·intro hp
    by_cases htail : a (m+1)≤ (p.2 : ℝ)
    ·exact Or.inl ⟨hp,htail⟩
    ·push Not at htail
     have ht1 : (p.2 : ℝ)< 1:=lt_trans htail (ha_lt1 (m+1))
     obtain ⟨r,hr1,hr2⟩:=ht_slot p.2 ht1
     have hrm : r< m+1:=by
      by_contra hge;push Not at hge
      have:=ha_le hge;linarith
     exact Or.inr ⟨⟨r,hrm⟩,hp,hr1,le_of_lt hr2⟩
   ·rintro (⟨hp,_⟩ | ⟨_,hp,_⟩) <;> exact hp
  rw [hcov]
  refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun r=>?_)
  ·have hTail_cl : IsClosed Tail:=isClosed_le continuous_const (cV.comp cS)
   have heq : Fp ⁻¹' C∩Tail =
     ((fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
      (recF (m+1)).1 (cwM K m j p.1.1)) ⁻¹' C)∩Tail:=by
    ext p;simp only [sIn,sPe]
    have hx : cwM K m j p.1.1∈Qb K m :=
     Q1 le_rfl j ⟨p.1.1,p.1.2,rfl⟩
    exact ⟨fun ⟨h1,h2⟩=>⟨by
      have h3:=hH_tail m p.2 _ hx h2
      rw [hgFun_eq m _ hx] at h3
      change HFun (p.2,cwM K m j p.1.1)∈C at h1
      rwa [h3] at h1,h2⟩,
     fun ⟨h1,h2⟩=>⟨by
      have h3:=hH_tail m p.2 _ hx h2
      rw [hgFun_eq m _ hx] at h3
      change HFun (p.2,cwM K m j p.1.1)∈C
      rwa [h3],h2⟩⟩
   rw [heq]
   exact (hC.preimage ((recF (m+1)).1.continuous.comp
    ((cDR.mp (cwCO K m j)).comp cF))).inter hTail_cl
  ·have hSl_cl : IsClosed (Sl r) :=
    (isClosed_le continuous_const (cV.comp cS)).inter
     (isClosed_le (cV.comp cS) cK)
   have heq : Fp ⁻¹' C∩Sl r =
     ((fun p : mCB (0 : Fin m→ ℝ) 1×uI =>
      recH r.val (Q0 ((2 : ℝ) ^ (r.val+1)*((p.2 : ℝ) - a r.val)),
       cwM K m j p.1.1)) ⁻¹' C)∩Sl r:=by
    ext p;simp only [sIn,sPe]
    exact ⟨fun ⟨h1,h2⟩=>⟨by
      have h3:=hH_on_slot r.val p.2 (cwM K m j p.1.1) h2.1 h2.2
      change HFun (p.2,cwM K m j p.1.1)∈C at h1
      rwa [h3] at h1,h2⟩,
     fun ⟨h1,h2⟩=>⟨by
      have h3:=hH_on_slot r.val p.2 (cwM K m j p.1.1) h2.1 h2.2
      change HFun (p.2,cwM K m j p.1.1)∈C
      rwa [h3],h2⟩⟩
   rw [heq]
   exact (hC.preimage ((recH r.val).continuous.comp
    ((Q3.comp (cK.mul ((cV.comp cS).sub cK))).prodMk
     ((cDR.mp (cwCO K m j)).comp cF)))).inter hSl_cl
 let g : C(K,L):=⟨fun x=>HFun (1,x),hH_cont.comp (cK.prodMk cI)⟩
 let H : cH f g :=
  {toFun:=HFun
   continuous_toFun:=hH_cont
   map_zero_left:=fun x=>by
    rw [hH_on_slot 0 0 x (by dsimp only [a];norm_num) (by dsimp only [a];norm_num)]
    have hcl0 : Q0 ((2 : ℝ) ^ 1*(((0 : uI) : ℝ) - a 0))=0 :=
     Q4 (by dsimp only [a];change (2 : ℝ) ^ 1*(0 - (1 - (1 / 2 : ℝ) ^ 0))≤ 0;norm_num)
    rw [hcl0,(recH 0).apply_zero];rfl
   map_one_left:=fun _=>rfl }
 refine ⟨g,fun n x hx=>?_,⟨H⟩⟩
 change HFun (1,x)∈Qb L n
 have hnot : ¬ (((1 : uI) : ℝ)< 1):=by change ¬ ((1 : ℝ)< 1);norm_num
 dsimp only [HFun];rw [dif_neg hnot,hgFun_eq n x hx]
 exact (recF (n+1)).2 n (Nat.lt_succ_self n) hx
end
section
abbrev Q5 {L : Type u} [tSp L] (g : C(L,L)) : Type u :=
 Z7 (fun _ : ℕ=>L) (fun _=>g)
abbrev Xg {L : Type u} [tSp L] (g : C(L,L)) (k : ℕ) (x : L) (t : uI) :
  Q5 g :=
 Qg (fun _=>g) k x t
lemma XE {L : Type u} [tSp L] (g : C(L,L)) (k : ℕ) (x : L) :
  Xg g k x 1=Xg g (k+1) (g x) 0 :=
 XK (fun _=>g) k x
def Q0v {L : Type u} [tSp L] (g : C(L,L)) : C(Q5 g,ℝ) :=
 XG (fun _=>g)
  (fun k p=>(k : ℝ)+(p.2 : ℝ))
  (fun _=>cK.add (cV.comp cS))
  (fun k _=>by
   change (k : ℝ)+((1 : uI) : ℝ)=((k+1 : ℕ) : ℝ)+((0 : uI) : ℝ)
   push_cast;simp)
def Q7 {L : Type u} [tSp L] (g : C(L,L)) :
  Q5 g→ ℕ×L×uI :=
 open Classical in
 Quot.lift
  (fun p : Σ _ : ℕ,L×uI =>
   if p.2.2=1 then (p.1+1,g p.2.1,0) else (p.1,p.2.1,p.2.2))
  (by
   rintro _ _ ⟨k,x⟩
   change (if (1 : uI)=1 then _ else _)=(if (0 : uI)=1 then _ else _)
   rw [if_pos rfl,if_neg zero_ne_one])
lemma Xv {L : Type u} [tSp L] (g : C(L,L))
  (k : ℕ) (x : L) {t : uI} (ht : t≠1) :
  Q7 g (Xg g k x t)=(k,x,t):=by
 classical
 change (if t=1 then _ else _)=_;rw [if_neg ht]
lemma XZ {L : Type u} [tSp L] (g : C(L,L)) (z : Q5 g) :
  ((Q7 g z).2.2 : ℝ)< 1:=by
 classical
 refine Quot.inductionOn z fun ⟨k,x,t⟩=>?_
 change ((if t=1 then (k+1,g x,(0 : uI)) else (k,x,t)).2.2 : ℝ)< 1
 split_ifs with ht
 ·exact zero_lt_one
 ·exact lt_of_le_of_ne t.2.2 (fun h=>ht (sEx h))
lemma ZE {L : Type u} [tSp L] (g : C(L,L)) (z : Q5 g) :
  Xg g (Q7 g z).1 (Q7 g z).2.1 (Q7 g z).2.2=z:=by
 classical
 refine Quot.inductionOn z fun ⟨k,x,t⟩=>?_
 change Xg g (if t=1 then (k+1,g x,(0 : uI)) else (k,x,t)).1
  (if t=1 then (k+1,g x,(0 : uI)) else (k,x,t)).2.1
  (if t=1 then (k+1,g x,(0 : uI)) else (k,x,t)).2.2=Xg g k x t
 split_ifs with ht
 ·subst ht;exact (XE g k x).symm
 ·rfl
lemma Q0p {L : Type u} [tSp L] (g : C(L,L)) (z : Q5 g) :
  Q0v g z=((Q7 g z).1 : ℝ)+((Q7 g z).2.2 : ℝ):=by
 conv_lhs=>rw [← ZE g z]
 rfl
lemma XY {L : Type u} [tSp L] (g : C(L,L))
  (U : ℕ→ Set (L×uI))
  (hU : ∀ k,IsOpen (U k))
  (hsat : ∀ k x,(x,1)∈U k↔(g x,0)∈U (k+1)) :
  IsOpen { z : Q5 g | ((Q7 g z).2.1,(Q7 g z).2.2)∈U (Q7 g z).1 }:=by
 classical
 change IsOpen (Quot.mk (SeqTelRel (fun _=>g)) ⁻¹'
  {z : Q5 g | ((Q7 g z).2.1,(Q7 g z).2.2)∈U (Q7 g z).1 })
 rw [isOpen_sigma_iff]
 intro k
 have heq : Sigma.mk k ⁻¹' (Quot.mk (SeqTelRel (fun _=>g)) ⁻¹'
   {z : Q5 g | ((Q7 g z).2.1,(Q7 g z).2.2)∈U (Q7 g z).1 })=U k:=by
  ext ⟨x,t⟩
  change ((Q7 g (Xg g k x t)).2.1,(Q7 g (Xg g k x t)).2.2)∈U (Q7 g (Xg g k x t)).1↔(x,t)∈U k
  by_cases ht : t=1
  ·subst ht
   have hc : Q7 g (Xg g k x 1)=(k+1,g x,0):=by
    rw [XE,Xv g (k+1) (g x) zero_ne_one]
   rw [hc];exact (hsat k x).symm
  ·rw [Xv g k x ht]
 rw [heq];exact hU k
instance instT2SpaceMappingTelescope {L : Type u} [tSp L] [T2Space L] (g : C(L,L)) :
  T2Space (Q5 g):=by
 classical
 refine ⟨fun z₁ z₂ hne=>?_⟩
 by_cases hh : Q0v g z₁≠Q0v g z₂
 ·obtain ⟨V₁,V₂,hV₁,hV₂,hz₁,hz₂,hdisj⟩:=t2_separation hh
  exact ⟨Q0v g ⁻¹' V₁,Q0v g ⁻¹' V₂,hV₁.preimage (Q0v g).continuous,
   hV₂.preimage (Q0v g).continuous,hz₁,hz₂,hdisj.preimage _⟩
 ·push Not at hh
  let k₁:=(Q7 g z₁).1;let x₁:=(Q7 g z₁).2.1;let t₁:=(Q7 g z₁).2.2
  let k₂:=(Q7 g z₂).1;let x₂:=(Q7 g z₂).2.1;let t₂:=(Q7 g z₂).2.2
  have ht₁_lt : (t₁ : ℝ)< 1:=XZ g z₁
  have ht₂_lt : (t₂ : ℝ)< 1:=XZ g z₂
  have heq_h : (k₁ : ℝ)+(t₁ : ℝ)=(k₂ : ℝ)+(t₂ : ℝ):=by
   rw [← Q0p,← Q0p];exact hh
  have hk_eq : k₁=k₂:=by
   by_contra hkne
   rcases lt_or_gt_of_ne hkne with hlt | hgt
   ·have : (k₁ : ℝ)+1≤ (k₂ : ℝ):=by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [t₂.2.1]
   ·have : (k₂ : ℝ)+1≤ (k₁ : ℝ):=by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith [t₁.2.1]
  have ht_eq : t₁=t₂:=sEx (by rw [hk_eq] at heq_h;linarith)
  have hx_ne : x₁≠x₂:=fun hxeq=>hne (by
   rw [← ZE g z₁,← ZE g z₂]
   change Xg g k₁ x₁ t₁=Xg g k₂ x₂ t₂
   rw [hk_eq,hxeq,ht_eq])
  obtain ⟨U₁,U₂,hU₁,hU₂,hx₁,hx₂,hUdisj⟩:=t2_separation hx_ne
  by_cases htpos : 0< (t₁ : ℝ)
  ·let W (U : Set L) (k : ℕ) : Set (L×uI) :=
    if k=k₁ then U×ˢ{ t : uI | 0< (t : ℝ)∧(t : ℝ)< 1 } else ∅
   have hW_open : ∀ U,IsOpen U→ ∀ k,IsOpen (W U k):=fun U hU k=>by
    dsimp only [W];split_ifs
    ·exact hU.prod ((isOpen_lt cK cV).inter
      (isOpen_lt cV cK))
    ·exact isOpen_empty
   have hW_sat : ∀ U k x,(x,1)∈W U k↔(g x,0)∈W U (k+1):=fun U k x=>by
    dsimp only [W];split_ifs <;> simp
   refine ⟨{ z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 },
       {z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 },
       XY g (W U₁) (hW_open U₁ hU₁) (hW_sat U₁),
       XY g (W U₂) (hW_open U₂ hU₂) (hW_sat U₂),
       by change (x₁,t₁)∈W U₁ k₁;dsimp only [W];rw [if_pos rfl];exact ⟨hx₁,htpos,ht₁_lt⟩,
       by change (x₂,t₂)∈W U₂ k₂;dsimp only [W];rw [if_pos hk_eq.symm];exact ⟨hx₂,ht_eq ▸ htpos,ht₂_lt⟩,?_⟩
   rw [sDL]
   intro z hz₁ hz₂
   change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 at hz₁
   change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 at hz₂
   dsimp only [W] at hz₁ hz₂
   split_ifs at hz₁ hz₂
   ·exact sDL.mp hUdisj hz₁.1 hz₂.1
   ·exact hz₁
  ·have ht0 : (t₁ : ℝ)=0:=le_antisymm (not_lt.mp htpos) t₁.2.1
   cases hk : k₁ with
   | zero =>
    let W (U : Set L) (k : ℕ) : Set (L×uI) :=
     if k=0 then U×ˢ{ t : uI | (t : ℝ)< 1 / 2 } else ∅
    have hW_open : ∀ U,IsOpen U→ ∀ k,IsOpen (W U k):=fun U hU k=>by
     dsimp only [W];split_ifs
     ·exact hU.prod (isOpen_lt cV cK)
     ·exact isOpen_empty
    have hW_sat : ∀ U k x,(x,1)∈W U k↔(g x,0)∈W U (k+1):=fun U k x=>by
     dsimp only [W]
     rw [if_neg (Nat.succ_ne_zero k)]
     split_ifs
     ·simp only [Set.mem_prod,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
      intro _;change ¬ ((1 : ℝ)< 1 / 2);norm_num
     ·rfl
    refine ⟨{ z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 },
        {z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 },
        XY g (W U₁) (hW_open U₁ hU₁) (hW_sat U₁),
        XY g (W U₂) (hW_open U₂ hU₂) (hW_sat U₂),
        by change (x₁,t₁)∈W U₁ k₁;dsimp only [W];rw [if_pos hk];exact ⟨hx₁,by change (t₁ : ℝ)< 1 / 2;linarith⟩,
        by change (x₂,t₂)∈W U₂ k₂;dsimp only [W];rw [if_pos (hk_eq.symm.trans hk)];exact ⟨hx₂,by change (t₂ : ℝ)< 1 / 2;rw [← ht_eq];linarith⟩,?_⟩
    rw [sDL]
    intro z hz₁ hz₂
    change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 at hz₁
    change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 at hz₂
    dsimp only [W] at hz₁ hz₂
    split_ifs at hz₁ hz₂
    ·exact sDL.mp hUdisj hz₁.1 hz₂.1
    ·exact hz₁
   | succ m =>
    let W (U : Set L) (k : ℕ) : Set (L×uI) :=
     if k=m then (g ⁻¹' U)×ˢ{ t : uI | (1 / 2 : ℝ)< (t : ℝ) }
     else if k=m+1 then U×ˢ{ t : uI | (t : ℝ)< 1 / 2 }
     else ∅
    have hW_open : ∀ U,IsOpen U→ ∀ k,IsOpen (W U k):=fun U hU k=>by
     dsimp only [W];split_ifs
     ·exact (hU.preimage g.continuous).prod (isOpen_lt cK cV)
     ·exact hU.prod (isOpen_lt cV cK)
     ·exact isOpen_empty
    have hW_sat : ∀ U k x,(x,1)∈W U k↔(g x,0)∈W U (k+1):=fun U k x=>by
     dsimp only [W]
     by_cases hkm : k=m
     ·subst hkm
      rw [if_pos rfl,if_neg (by omega : k+1≠k),if_pos rfl]
      simp only [Set.mem_prod,sPe,Set.mem_ofPred_eq]
      exact ⟨fun ⟨h,_⟩=>⟨h,by change (0 : ℝ)< 1 / 2;norm_num⟩,
       fun ⟨h,_⟩=>⟨h,by change (1 / 2 : ℝ)< 1;norm_num⟩⟩
     ·rw [if_neg hkm]
      by_cases hkm1 : k=m+1
      ·subst hkm1
       rw [if_pos rfl,if_neg (by omega),if_neg (by omega)]
       simp only [Set.mem_prod,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
       intro _;change ¬ ((1 : ℝ)< 1 / 2);norm_num
      ·rw [if_neg hkm1,if_neg (by omega : k+1≠m+1)]
       by_cases hkm0 : k+1=m
       ·rw [if_pos hkm0]
        simp only [Set.mem_empty_iff_false,Set.mem_prod,Set.mem_ofPred_eq,false_iff,not_and]
        intro _;change ¬ ((1 / 2 : ℝ)< 0);norm_num
       ·rw [if_neg hkm0];rfl
    refine ⟨{ z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 },
        {z | ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 },
        XY g (W U₁) (hW_open U₁ hU₁) (hW_sat U₁),
        XY g (W U₂) (hW_open U₂ hU₂) (hW_sat U₂),
        by change (x₁,t₁)∈W U₁ k₁;dsimp only [W];rw [if_neg (by omega),if_pos hk];exact ⟨hx₁,by change (t₁ : ℝ)< 1 / 2;linarith⟩,
        by change (x₂,t₂)∈W U₂ k₂;dsimp only [W];rw [if_neg (by omega),if_pos (hk_eq.symm.trans hk)];exact ⟨hx₂,by change (t₂ : ℝ)< 1 / 2;rw [← ht_eq];linarith⟩,?_⟩
    rw [sDL]
    intro z hz₁ hz₂
    change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₁ (Q7 g z).1 at hz₁
    change ((Q7 g z).2.1,(Q7 g z).2.2)∈W U₂ (Q7 g z).1 at hz₂
    dsimp only [W] at hz₁ hz₂
    split_ifs at hz₁ hz₂
    ·exact sDL.mp hUdisj hz₁.1 hz₂.1
    ·exact sDL.mp hUdisj hz₁.1 hz₂.1
    ·exact hz₁
end
section
variable {L : Type u} [tSp L] [T2Space L] [Topology.CWComplex (sU : Set L)]
lemma Q29 (B : Set (L×uI))
  (hB : ∀ (m : ℕ) (j : cwC L m),
   IsClosed (B∩(cwK L m j×ˢsU))) :
  IsClosed B:=by
 rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
 rintro ⟨x₀,t₀⟩ hx₀
 have hslice_open : IsOpen { t : uI | (x₀,t)∉B }:=by
  obtain ⟨m,hm⟩:=QF (L:=L) x₀
  rcases sIU.mp hm with ⟨k,hk⟩
  rcases sIU.mp hk with ⟨_,hk'⟩
  rcases sIU.mp hk' with ⟨j,hj⟩
  have hcl : IsClosed { t : uI | (x₀,t)∈B }:=by
   have heq : { t : uI | (x₀,t)∈B } =
     (fun t : uI=>(x₀,t)) ⁻¹' (B∩(cwK L k j×ˢsU)):=by
    ext t;simp [hj]
   rw [heq];exact (hB k j).preimage (cK.prodMk cI)
  exact hcl.isOpen_compl
 obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hslice_open t₀ hx₀
 let δ : ℝ:=ε / 2
 have hδ : 0< δ:=half_pos hε
 let J : Set uI:=mCB t₀ δ
 let J₀ : Set uI:=mB t₀ δ
 have hJ_comp : IsCompact J:=(isCompact_closedBall t₀ δ)
 have hJ₀_open : IsOpen J₀:=Metric.isOpen_ball
 let O : Set L:={ x | ∀ t∈J,(x,t)∉B }
 have hO_open : IsOpen O:=by
  rw [← isClosed_compl_iff]
  refine Topology.CWComplex.closed' (C:=(sU : Set L)) Oᶜ (Set.subset_univ _) fun m j=>?_
  have hcomp_prod : IsCompact (cwK L m j×ˢJ) :=
   ((isCompact_closedBall (0 : Fin m→ ℝ) 1).image_of_continuousOn
    (cwCO L m j)).prod hJ_comp
  have hcl_sub : IsClosed (B∩(cwK L m j×ˢJ)):=by
   have heq : B∩(cwK L m j×ˢJ) =
     (B∩(cwK L m j×ˢsU)) ∩
      (sU×ˢJ):=by ext ⟨x,t⟩;simp [and_assoc]
   rw [heq];exact (hB m j).inter (isClosed_univ.prod Metric.isClosed_closedBall)
  have himg : IsClosed (Prod.fst '' (B∩(cwK L m j×ˢJ))) :=
   ((hcomp_prod.of_isClosed_subset hcl_sub Set.inter_subset_right).image cF).isClosed
  convert himg using 1
  ext x
  simp only [sIn,Set.mem_compl_iff,sIm,Prod.exists,Set.mem_prod]
  constructor
  ·rintro ⟨hxO,hxm⟩
   have hex : ∃ t∈J,(x,t)∈B:=by
    by_contra hall;push Not at hall;exact hxO hall
   rcases hex with ⟨t,htJ,hxtB⟩
   exact ⟨x,t,⟨hxtB,hxm,htJ⟩,rfl⟩
  ·rintro ⟨_,t,⟨hxtB,hxm,htJ⟩,rfl⟩
   exact ⟨fun hall=>hall t htJ hxtB,hxm⟩
 have hx₀O : x₀∈O:=fun t htJ=>hball (Metric.closedBall_subset_ball (by dsimp only [δ];linarith) htJ)
 refine Filter.mem_of_superset ((hO_open.prod hJ₀_open).mem_nhds ⟨hx₀O,Metric.mem_ball_self hδ⟩) ?_
 rintro ⟨x,t⟩ ⟨hxO,htJ₀⟩
 exact hxO t (bSC htJ₀)
def QY {n : ℕ} (v : Fin (n+1)→ ℝ) : Fin n→ ℝ:=fun i=>v i.castSucc
def QA {n : ℕ} (v : Fin (n+1)→ ℝ) : ℝ:=v (Fin.last n)
lemma Zt {n : ℕ} (v : Fin (n+1)→ ℝ) :
  v∈mB (0 : Fin (n+1)→ ℝ) 1 ↔
   QY v∈mB (0 : Fin n→ ℝ) 1∧|QA v|< 1:=by
 simp only [mBm,dZR,pi_norm_lt_iff zero_lt_one,rNA]
 constructor
 ·intro h;exact ⟨fun i=>h i.castSucc,h (Fin.last n)⟩
 ·rintro ⟨h1,h2⟩ j
  exact Fin.lastCases h2 h1 j
lemma QL {n : ℕ} (v : Fin (n+1)→ ℝ) :
  v∈mCB (0 : Fin (n+1)→ ℝ) 1 ↔
   QY v∈mCB (0 : Fin n→ ℝ) 1∧|QA v|≤ 1:=by
 simp only [mCm,dZR,pi_norm_le_iff_of_nonneg zero_le_one,rNA]
 constructor
 ·intro h;exact ⟨fun i=>h i.castSucc,h (Fin.last n)⟩
 ·rintro ⟨h1,h2⟩ j
  exact Fin.lastCases h2 h1 j
def Q4j (L : Type u) [tSp L] [Topology.CWComplex (sU : Set L)] : ℕ→ Type u
 | 0=>ℕ×cwC L 0
 | n+1=>(ℕ×cwC L (n+1)) ⊕
      (ℕ×cwC L n)
def Q09 (g : C(L,L)) (n : ℕ) (k : ℕ)
  (α : cwC L n) :
  PartialEquiv (Fin n→ ℝ) (Q5 g) :=
 {toFun:=fun v=>Xg g k (cwM L n α v) 0
  invFun:=fun z=>(cwM L n α).symm (Q7 g z).2.1
  source:=mB (0 : Fin n→ ℝ) 1
  target:={ z | (Q7 g z).1=k∧(Q7 g z).2.2=0 ∧
   (Q7 g z).2.1∈cwO L n α }
  map_source':=fun v hv=>by
   change (Q7 g (Xg g k _ 0)).1=k∧(Q7 g (Xg g k _ 0)).2.2=0∧_
   rw [Xv g k _ zero_ne_one]
   exact ⟨rfl,rfl,⟨v,hv,rfl⟩⟩
  map_target':=fun z hz=>by
   have hzt : (Q7 g z).2.1∈(cwM L n α).target:=by
    rw [Xb n α];exact hz.2.2
   have:=(cwM L n α).map_target hzt
   rwa [cwSE L n α] at this
  left_inv':=fun v hv=>by
   rw [Xv g k _ zero_ne_one]
   exact (cwM L n α).left_inv
    (by rw [cwSE L n α];exact hv)
  right_inv':=fun z hz=>by
   have hzt : (Q7 g z).2.1∈(cwM L n α).target:=by
    rw [Xb n α];exact hz.2.2
   rw [(cwM L n α).right_inv hzt,← hz.1,← hz.2.1,ZE] }
def Q06 (g : C(L,L)) (n : ℕ) (k : ℕ)
  (β : cwC L n) :
  PartialEquiv (Fin (n+1)→ ℝ) (Q5 g) :=
 {toFun:=fun v =>
   Xg g k (cwM L n β (QY v))
    (Q0 ((QA v+1) / 2))
  invFun:=fun z =>
   Fin.snoc ((cwM L n β).symm (Q7 g z).2.1)
    (2*((Q7 g z).2.2 : ℝ) - 1)
  source:=mB (0 : Fin (n+1)→ ℝ) 1
  target:={ z | (Q7 g z).1=k∧0< ((Q7 g z).2.2 : ℝ) ∧
   (Q7 g z).2.1∈cwO L n β }
  map_source':=fun v hv=>by
   obtain ⟨hv1,hv2⟩:=(Zt v).mp hv
   have hlt : -1< QA v∧QA v< 1:=abs_lt.mp hv2
   have hcl_val : (Q0 ((QA v+1) / 2) : ℝ)=(QA v+1) / 2 :=
    Qd (by linarith) (by linarith)
   have hne1 : Q0 ((QA v+1) / 2)≠1:=fun h=>by
    have h1 : (Q0 ((QA v+1) / 2) : ℝ)=1:=cA Subtype.val h
    linarith
   change (Q7 g (Xg g k _ _)).1=k∧0< ((Q7 g (Xg g k _ _)).2.2 : ℝ)∧_
   rw [Xv g k _ hne1]
   exact ⟨rfl,by rw [hcl_val];linarith,⟨QY v,hv1,rfl⟩⟩
  map_target':=fun z hz=>by
   have hzt : (Q7 g z).2.1∈(cwM L n β).target:=by
    rw [Xb n β];exact hz.2.2
   have hv1 : (cwM L n β).symm (Q7 g z).2.1∈mB (0 : Fin n→ ℝ) 1:=by
    have:=(cwM L n β).map_target hzt
    rwa [cwSE L n β] at this
   rw [Zt]
   refine ⟨by convert hv1 using 1;ext i;simp [QY],?_⟩
   change |Fin.snoc (α:=fun _=>ℝ) _ _ (Fin.last n)|< 1
   rw [Fin.snoc_last,abs_lt]
   exact ⟨by linarith [hz.2.1],by linarith [XZ g z]⟩
  left_inv':=fun v hv=>by
   obtain ⟨hv1,hv2⟩:=(Zt v).mp hv
   have hlt : -1< QA v∧QA v< 1:=abs_lt.mp hv2
   have hcl_val : (Q0 ((QA v+1) / 2) : ℝ)=(QA v+1) / 2 :=
    Qd (by linarith) (by linarith)
   have hne1 : Q0 ((QA v+1) / 2)≠1:=fun h=>by
    have h1 : (Q0 ((QA v+1) / 2) : ℝ)=1:=cA Subtype.val h
    linarith
   rw [Xv g k _ hne1,
    (cwM L n β).left_inv
     (by rw [cwSE L n β];exact hv1),hcl_val]
   ext j
   refine Fin.lastCases ?_ (fun i=>?_) j
   ·rw [Fin.snoc_last];dsimp only [QA];ring
   ·rw [Fin.snoc_castSucc];rfl
  right_inv':=fun z hz=>by
   have hzt : (Q7 g z).2.1∈(cwM L n β).target:=by
    rw [Xb n β];exact hz.2.2
   have hinit : QY (Fin.snoc ((cwM L n β).symm (Q7 g z).2.1)
     (2*((Q7 g z).2.2 : ℝ) - 1)) =
     (cwM L n β).symm (Q7 g z).2.1:=by
    ext i;simp [QY]
   have hlast : QA (Fin.snoc ((cwM L n β).symm (Q7 g z).2.1)
     (2*((Q7 g z).2.2 : ℝ) - 1))=2*((Q7 g z).2.2 : ℝ) - 1:=by
    simp [QA]
   rw [hinit,hlast,(cwM L n β).right_inv hzt]
   have hcl : Q0 ((2*((Q7 g z).2.2 : ℝ) - 1+1) / 2)=(Q7 g z).2.2:=by
    apply sEx
    have heq : (2*((Q7 g z).2.2 : ℝ) - 1+1) / 2=((Q7 g z).2.2 : ℝ):=by ring
    rw [heq,Qd (Q7 g z).2.2.2.1 (Q7 g z).2.2.2.2]
   rw [hcl,← hz.1,ZE] }
def Q1p (g : C(L,L)) : (n : ℕ)→ Q4j L n→ PartialEquiv (Fin n→ ℝ) (Q5 g)
 | 0,(k,α)=>Q09 g 0 k α
 | n+1,Sum.inl (k,α)=>Q09 g (n+1) k α
 | n+1,Sum.inr (k,β)=>Q06 g n k β
omit [T2Space L] in
lemma ZG (g : C(L,L)) (n k : ℕ)
  (α : cwC L n) :
  ContinuousOn (Q09 g n k α).symm (Q09 g n k α).target:=by
 classical
 rw [cDR,continuous_def]
 intro U hU
 have hcs:=(cwCS L n α)
 rw [cDR,continuous_def] at hcs
 have hU_open_tgt : IsOpen (((cwM L n α).target.domRestrict
   (cwM L n α).symm) ⁻¹' U):=hcs U hU
 rw [isOpen_induced_iff] at hU_open_tgt
 obtain ⟨W_L,hWL_open,hWL_eq⟩:=hU_open_tgt
 let Wk : ℕ→ Set (L×uI):=match k with
  | 0=>fun m=>if m=0 then W_L×ˢ{ t : uI | (t : ℝ)< 1 / 2 } else ∅
  | k'+1=>fun m =>
    if m=k' then (g ⁻¹' W_L)×ˢ{ t : uI | (1 / 2 : ℝ)< (t : ℝ) }
    else if m=k'+1 then W_L×ˢ{ t : uI | (t : ℝ)< 1 / 2 }
    else ∅
 have hWk_open : ∀ m,IsOpen (Wk m):=by
  cases k with
  | zero =>
   intro m;dsimp only [Wk];split_ifs
   ·exact hWL_open.prod (isOpen_lt cV cK)
   ·exact isOpen_empty
  | succ k' =>
   intro m;dsimp only [Wk];split_ifs
   ·exact (hWL_open.preimage g.continuous).prod (isOpen_lt cK cV)
   ·exact hWL_open.prod (isOpen_lt cV cK)
   ·exact isOpen_empty
 have hWk_sat : ∀ m x,(x,1)∈Wk m↔(g x,0)∈Wk (m+1):=by
  cases k with
  | zero =>
   intro m x;dsimp only [Wk]
   rw [if_neg (Nat.succ_ne_zero m)]
   split_ifs
   ·simp only [Set.mem_prod,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
    intro _;change ¬ ((1 : ℝ)< 1 / 2);norm_num
   ·rfl
  | succ k' =>
   intro m x;dsimp only [Wk]
   by_cases h1 : m=k'
   ·subst h1;rw [if_pos rfl,if_neg (by omega),if_pos rfl]
    simp only [Set.mem_prod,sPe,Set.mem_ofPred_eq]
    exact ⟨fun ⟨h,_⟩=>⟨h,by change (0 : ℝ)< 1 / 2;norm_num⟩,
     fun ⟨h,_⟩=>⟨h,by change (1 / 2 : ℝ)< 1;norm_num⟩⟩
   ·rw [if_neg h1]
    by_cases h2 : m=k'+1
    ·subst h2;rw [if_pos rfl,if_neg (by omega),if_neg (by omega)]
     simp only [Set.mem_prod,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
     intro _;change ¬ ((1 : ℝ)< 1 / 2);norm_num
    ·rw [if_neg h2,if_neg (by omega : m+1≠k'+1)]
     by_cases h3 : m+1=k'
     ·rw [if_pos h3]
      simp only [Set.mem_empty_iff_false,Set.mem_prod,Set.mem_ofPred_eq,false_iff,not_and]
      intro _;change ¬ ((1 / 2 : ℝ)< 0);norm_num
     ·rw [if_neg h3];rfl
 let O_tel : Set (Q5 g) :=
  {z | ((Q7 g z).2.1,(Q7 g z).2.2)∈Wk (Q7 g z).1 }
 have hO_open : IsOpen O_tel:=XY g Wk hWk_open hWk_sat
 have hpre : (Subtype.val : (Q09 g n k α).target→ Q5 g) ⁻¹' O_tel =
   ((Q09 g n k α).target.domRestrict (Q09 g n k α).symm) ⁻¹' U:=by
  ext ⟨z,hz⟩
  have hzt : (Q7 g z).2.1∈(cwM L n α).target:=by
   rw [Xb n α];exact hz.2.2
  have hmem_WL : (Q7 g z).2.1∈W_L ↔
    (cwM L n α).symm (Q7 g z).2.1∈U:=by
   have:=Set.ext_iff.mp hWL_eq ⟨(Q7 g z).2.1,hzt⟩
   exact this
  change ((Q7 g z).2.1,(Q7 g z).2.2)∈Wk (Q7 g z).1 ↔
   (cwM L n α).symm (Q7 g z).2.1∈U
  rw [hz.1,hz.2.1,← hmem_WL]
  cases k with
  | zero =>
   dsimp only [Wk];rw [if_pos rfl]
   simp only [Set.mem_prod,Set.mem_ofPred_eq]
   exact ⟨And.left,fun h=>⟨h,by change (0 : ℝ)< 1 / 2;norm_num⟩⟩
  | succ k' =>
   dsimp only [Wk];rw [if_neg (by omega),if_pos rfl]
   simp only [Set.mem_prod,Set.mem_ofPred_eq]
   exact ⟨And.left,fun h=>⟨h,by change (0 : ℝ)< 1 / 2;norm_num⟩⟩
 rw [← hpre];exact hO_open.preimage cV
omit [T2Space L] in
lemma Q1h (g : C(L,L)) (n k : ℕ)
  (β : cwC L n) :
  ContinuousOn (Q06 g n k β).symm (Q06 g n k β).target:=by
 classical
 rw [cDR,continuous_def]
 intro U hU
 let φ:=cwM L n β
 let T_open : Set (L×uI):=φ.target×ˢ{ t : uI | 0< (t : ℝ)∧(t : ℝ)< 1 }
 have hsnoc_cont : Continuous (fun p : (Fin n→ ℝ)×ℝ=>Fin.snoc (α:=fun _=>ℝ) p.1 p.2) :=
  continuous_pi fun j =>
   Fin.lastCases
    (by simp only [Fin.snoc_last];exact cS)
    (fun i=>by simp only [Fin.snoc_castSucc];exact (continuous_apply i).comp cF) j
 have hprod_cont : Continuous (fun p : T_open =>
   Fin.snoc (α:=fun _=>ℝ) (φ.symm p.1.1) (2*(p.1.2 : ℝ) - 1)):=by
  have hcs:=cwCS L n β
  rw [cDR] at hcs
  exact hsnoc_cont.comp
   ((hcs.comp (cMk (cF.comp cV) (fun p=>p.2.1))).prodMk
    ((cK.mul (cV.comp (cS.comp cV))).sub cK))
 have hpre_open : IsOpen ((fun p : T_open=>Fin.snoc (α:=fun _=>ℝ) (φ.symm p.1.1) (2*(p.1.2 : ℝ) - 1)) ⁻¹' U) :=
  hU.preimage hprod_cont
 rw [isOpen_induced_iff] at hpre_open
 obtain ⟨W_P,hWP_open,hWP_eq⟩:=hpre_open
 let Wk (m : ℕ) : Set (L×uI) :=
  if m=k then W_P∩(sU×ˢ{ t : uI | 0< (t : ℝ)∧(t : ℝ)< 1 }) else ∅
 have hWk_open : ∀ m,IsOpen (Wk m):=fun m=>by
  dsimp only [Wk];split_ifs
  ·exact hWP_open.inter (isOpen_univ.prod ((isOpen_lt cK cV).inter
    (isOpen_lt cV cK)))
  ·exact isOpen_empty
 have hWk_sat : ∀ m x,(x,1)∈Wk m↔(g x,0)∈Wk (m+1):=fun m x=>by
  dsimp only [Wk];split_ifs <;> simp
 let O_tel : Set (Q5 g) :=
  {z | ((Q7 g z).2.1,(Q7 g z).2.2)∈Wk (Q7 g z).1 }
 have hO_open : IsOpen O_tel:=XY g Wk hWk_open hWk_sat
 have hpre : (Subtype.val : (Q06 g n k β).target→ Q5 g) ⁻¹' O_tel =
   ((Q06 g n k β).target.domRestrict (Q06 g n k β).symm) ⁻¹' U:=by
  ext ⟨z,hz⟩
  have hzt : (Q7 g z).2.1∈φ.target:=by
   rw [Xb n β];exact hz.2.2
  have hmemT : ((Q7 g z).2.1,(Q7 g z).2.2)∈T_open :=
   ⟨hzt,hz.2.1,XZ g z⟩
  have hmem_WP : ((Q7 g z).2.1,(Q7 g z).2.2)∈W_P ↔
    Fin.snoc (φ.symm (Q7 g z).2.1) (2*((Q7 g z).2.2 : ℝ) - 1)∈U :=
   Set.ext_iff.mp hWP_eq ⟨((Q7 g z).2.1,(Q7 g z).2.2),hmemT⟩
  change ((Q7 g z).2.1,(Q7 g z).2.2)∈Wk (Q7 g z).1 ↔
   Fin.snoc (φ.symm (Q7 g z).2.1) (2*((Q7 g z).2.2 : ℝ) - 1)∈U
  rw [hz.1,← hmem_WP]
  dsimp only [Wk];rw [if_pos rfl]
  simp only [sIn,Set.mem_prod,sUn,true_and,Set.mem_ofPred_eq]
  exact ⟨And.left,fun h=>⟨h,hz.2.1,XZ g z⟩⟩
 rw [← hpre];exact hO_open.preimage cV
theorem ZZ (g : C(L,L))
  (hg : ∀ n : ℕ,Set.MapsTo g (Qb L n) (Qb L n)) :
  Nonempty (Topology.CWComplex (sU : Set (Q5 g))):=by
 classical
 refine ⟨Topology.CWComplex.mk (Q4j L) (Q1p g) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
 ·intro n j
  cases n with
  | zero=>rcases j with ⟨k,α⟩;rfl
  | succ n=>rcases j with ⟨k,α⟩ | ⟨k,β⟩ <;> rfl
 ·intro n j
  cases n with
  | zero =>
   rcases j with ⟨k,α⟩
   exact ((Q6 (fun _=>g) k).comp (cI.prodMk cK)).comp_continuousOn
    (cwCO L 0 α)
  | succ n =>
   rcases j with ⟨k,α⟩ | ⟨k,β⟩
   ·exact ((Q6 (fun _=>g) k).comp (cI.prodMk cK)).comp_continuousOn
     (cwCO L (n+1) α)
   ·rw [cDR]
    have hinit_cont : Continuous (fun v : mCB (0 : Fin (n+1)→ ℝ) 1=>QY v.1) :=
     continuous_pi fun i=>(continuous_apply i.castSucc).comp cV
    have hlast_cont : Continuous (fun v : mCB (0 : Fin (n+1)→ ℝ) 1=>QA v.1) :=
     (continuous_apply (Fin.last n)).comp cV
    exact (Q6 (fun _=>g) k).comp
     (((cwCO L n β).comp_continuous hinit_cont
      fun v=>((QL v.1).mp v.2).1).prodMk
      (Q3.comp ((hlast_cont.add cK).div_const 2)))
 ·intro n j
  cases n with
  | zero=>rcases j with ⟨k,α⟩;exact ZG g 0 k α
  | succ n =>
   rcases j with ⟨k,α⟩ | ⟨k,β⟩
   ·exact ZG g (n+1) k α
   ·exact Q1h g n k β
 ·rintro ⟨n₁,j₁⟩ _ ⟨n₂,j₂⟩ _ hne
  change Disjoint _ _
  rw [sDL]
  rintro z ⟨v₁,hv₁,rfl⟩ ⟨v₂,hv₂,hEq⟩
  have htgt1 : Q1p g n₁ j₁ v₁∈(Q1p g n₁ j₁).target :=
   (Q1p g n₁ j₁).map_source (by
    cases n₁ with
    | zero=>rcases j₁ with ⟨k₁,α₁⟩;exact hv₁
    | succ n₁=>rcases j₁ with ⟨k₁,α₁⟩ | ⟨k₁,β₁⟩ <;> exact hv₁)
  have htgt2 : Q1p g n₁ j₁ v₁∈(Q1p g n₂ j₂).target :=
   hEq ▸ (Q1p g n₂ j₂).map_source (by
    cases n₂ with
    | zero=>rcases j₂ with ⟨k₂,α₂⟩;exact hv₂
    | succ n₂=>rcases j₂ with ⟨k₂,α₂⟩ | ⟨k₂,β₂⟩ <;> exact hv₂)
  have hcell_eq : ∀ {m₁ m₂} {c₁ : cwC L m₁}
    {c₂ : cwC L m₂} {x : L},
    x∈cwO L m₁ c₁ →
    x∈cwO L m₂ c₂ →
    (⟨m₁,c₁⟩ : Σ r,cwC L r)=⟨m₂,c₂⟩:=by
   intro m₁ m₂ c₁ c₂ x hx₁ hx₂
   by_contra hcne
   exact sDL.mp (cwPD L
    (sUn ⟨m₁,c₁⟩) (sUn ⟨m₂,c₂⟩) hcne) hx₁ hx₂
  cases n₁ with
  | zero =>
   rcases j₁ with ⟨k₁,α₁⟩
   cases n₂ with
   | zero =>
    rcases j₂ with ⟨k₂,α₂⟩
    have hk : k₁=k₂:=htgt1.1.symm.trans htgt2.1
    have hα:=hcell_eq htgt1.2.2 htgt2.2.2
    have hα' : α₁=α₂:=eq_of_heq ((Sigma.mk.inj_iff (a₁:=0) (a₂:=0)).mp hα).2
    subst hk;subst hα';exact hne rfl
   | succ n₂ =>
    rcases j₂ with ⟨k₂,α₂⟩ | ⟨k₂,β₂⟩
    ·have hα:=hcell_eq htgt1.2.2 htgt2.2.2
     have : 0=n₂+1:=cA Sigma.fst hα;omega
    ·have h0 : ((Q7 g (Q1p g 0 (k₁,α₁) v₁)).2.2 : ℝ)=0:=cA Subtype.val htgt1.2.1
     linarith [htgt2.2.1]
  | succ n₁ =>
   rcases j₁ with ⟨k₁,α₁⟩ | ⟨k₁,β₁⟩
   ·cases n₂ with
    | zero =>
     rcases j₂ with ⟨k₂,α₂⟩
     have hα:=hcell_eq htgt1.2.2 htgt2.2.2
     have : n₁+1=0:=cA Sigma.fst hα;omega
    | succ n₂ =>
     rcases j₂ with ⟨k₂,α₂⟩ | ⟨k₂,β₂⟩
     ·have hk : k₁=k₂:=htgt1.1.symm.trans htgt2.1
      have hα:=hcell_eq htgt1.2.2 htgt2.2.2
      have hn : n₁=n₂:=by
       have h1 : n₁+1=n₂+1:=cA Sigma.fst hα
       omega
      subst hn;subst hk
      have hα' : α₁=α₂:=eq_of_heq ((Sigma.mk.inj_iff (a₁:=n₁+1) (a₂:=n₁+1)).mp hα).2
      subst hα';exact hne rfl
     ·have h0 : ((Q7 g (Q1p g (n₁+1) (Sum.inl (k₁,α₁)) v₁)).2.2 : ℝ)=0 :=
       cA Subtype.val htgt1.2.1
      linarith [htgt2.2.1]
   ·cases n₂ with
    | zero =>
     rcases j₂ with ⟨k₂,α₂⟩
     have h0 : ((Q7 g (Q1p g (n₁+1) (Sum.inr (k₁,β₁)) v₁)).2.2 : ℝ)=0 :=
      cA Subtype.val htgt2.2.1
     linarith [htgt1.2.1]
    | succ n₂ =>
     rcases j₂ with ⟨k₂,α₂⟩ | ⟨k₂,β₂⟩
     ·have h0 : ((Q7 g (Q1p g (n₁+1) (Sum.inr (k₁,β₁)) v₁)).2.2 : ℝ)=0 :=
       cA Subtype.val htgt2.2.1
      linarith [htgt1.2.1]
     ·have hk : k₁=k₂:=htgt1.1.symm.trans htgt2.1
      have hβ:=hcell_eq htgt1.2.2 htgt2.2.2
      have hn : n₁=n₂:=cA Sigma.fst hβ
      subst hn;subst hk
      have hβ' : β₁=β₂:=eq_of_heq ((Sigma.mk.inj_iff (a₁:=n₁) (a₂:=n₁)).mp hβ).2
      subst hβ';exact hne rfl
 ·
  let mkH : ∀ (m : ℕ),ℕ→ cwC L m→ Q4j L m
   | 0,k,α=>(k,α)
   | _+1,k,α=>Sum.inl (k,α)
  have hmkH_mem : ∀ (m k : ℕ) (α : cwC L m) (x : L),
    x∈cwK L m α →
    Xg g k x 0∈(Q1p g m (mkH m k α)) '' mCB (0 : Fin m→ ℝ) 1:=by
   intro m k α x ⟨w,hw,hwx⟩
   cases m with
   | zero=>exact ⟨w,hw,cA (fun y=>Xg g k y 0) hwx⟩
   | succ m=>exact ⟨w,hw,cA (fun y=>Xg g k y 0) hwx⟩
  intro n j
  cases n with
  | zero =>
   refine ⟨fun _=>∅,fun v hv=>?_⟩
   rw [mSm,dZR] at hv
   have : ‖v‖=0:=by rw [Subsingleton.elim v 0,norm_zero]
   linarith
  | succ n =>
   rcases j with ⟨k,α⟩ | ⟨k,β⟩
   ·obtain ⟨I,hI⟩:=cwMT L (n+1) α
    refine ⟨fun m=>(I m).image (mkH m k),fun v hv=>?_⟩
    have hmem:=hI hv
    rcases sIU.mp hmem with ⟨m,hm⟩
    rcases sIU.mp hm with ⟨hmn,hm'⟩
    rcases sIU.mp hm' with ⟨c,hc⟩
    rcases sIU.mp hc with ⟨hcI,hxc⟩
    exact sIU.mpr ⟨m,sIU.mpr ⟨hmn,sIU.mpr ⟨mkH m k c,
     sIU.mpr ⟨fMI.mpr ⟨c,hcI,rfl⟩,hmkH_mem m k c _ hxc⟩⟩⟩⟩
   ·
    obtain ⟨I_bd,hI_bd⟩:=cwMT L n β
    have hcomp_top : IsCompact (g '' cwK L n β) :=
     ((isCompact_closedBall (0 : Fin n→ ℝ) 1).image_of_continuousOn
      (cwCO L n β)).image g.continuous
    obtain ⟨F_top,hF_top⟩:=XB hcomp_top
    let I_top : ∀ m : ℕ,Finset (cwC L m):=fun m =>
     (F_top.filter (fun p=>p.1=m)).attach.image fun p =>
      cast (cA (cwC L)
       ((Finset.mem_filter (s:=F_top) (p:=fun q=>q.1=m)).mp p.2).2) p.1.2
    let I_fin : ∀ m : ℕ,Finset (Q4j L m):=fun m =>
     (if hmn : m=n then {mkH m k (cast (cA (cwC L) hmn.symm) β)} else ∅) ∪
     ((I_top m).image (mkH m (k+1))) ∪
     (match m with
      | 0=>∅
      | m'+1=>(I_bd m').image (fun c=>Sum.inr (k,c)))
    refine ⟨I_fin,fun v hv=>?_⟩
    have hv_cl : v∈mCB (0 : Fin (n+1)→ ℝ) 1:=sSC hv
    obtain ⟨hinit_cl,hlast_le⟩:=(QL v).mp hv_cl
    have hv_norm : ‖v‖=1:=by rwa [mSm,dZR] at hv
    by_cases hlast_neg : QA v=-1
    ·have hcl0 : Q0 ((QA v+1) / 2)=0:=Q4 (by linarith)
     change Xg g k (cwM L n β (QY v))
      (Q0 ((QA v+1) / 2))∈_
     rw [hcl0]
     refine sIU.mpr ⟨n,sIU.mpr ⟨Nat.lt_succ_self n,
      sIU.mpr ⟨mkH n k β,sIU.mpr ⟨?_,
       hmkH_mem n k β _ ⟨QY v,hinit_cl,rfl⟩⟩⟩⟩⟩
     dsimp only [I_fin];rw [Finset.mem_union,Finset.mem_union];left;left
     rw [dif_pos rfl];exact Finset.mem_singleton_self _
    ·by_cases hlast_pos : QA v=1
     ·have hcl1 : Q0 ((QA v+1) / 2)=1:=Q2 (by linarith)
      change Xg g k (cwM L n β (QY v))
       (Q0 ((QA v+1) / 2))∈_
      rw [hcl1,XE]
      let y:=g (cwM L n β (QY v))
      have hy_sk : y∈Qb L n:=hg n (Q1 le_rfl β ⟨QY v,hinit_cl,rfl⟩)
      have hy_top : y∈g '' cwK L n β :=
       ⟨_,⟨QY v,hinit_cl,rfl⟩,rfl⟩
      rcases sI2.mp (hF_top hy_top) with ⟨⟨m,c⟩,hmcF,hyc⟩
      have hmn : m≤ n:=by
       by_contra hgt;push Not at hgt
       exact sDL.mp (Qc hgt c) hyc hy_sk
      have hc_Itop : c∈I_top m:=by
       dsimp only [I_top]
       exact fMI.mpr ⟨⟨⟨m,c⟩,fMF.mpr ⟨hmcF,rfl⟩⟩,Finset.mem_attach _ _,rfl⟩
      refine sIU.mpr ⟨m,sIU.mpr ⟨Nat.lt_succ_of_le hmn,
       sIU.mpr ⟨mkH m (k+1) c,sIU.mpr ⟨?_,
        hmkH_mem m (k+1) c y (Topology.RelCWComplex.openCell_subset_closedCell (C:=(sU : Set L)) m c hyc)⟩⟩⟩⟩
      dsimp only [I_fin];rw [Finset.mem_union,Finset.mem_union];left;right
      exact fMI.mpr ⟨c,hc_Itop,rfl⟩
     ·have hlast_lt : |QA v|< 1:=by
       have h1:=abs_le.mp hlast_le
       exact abs_lt.mpr ⟨lt_of_le_of_ne h1.1 (Ne.symm hlast_neg),lt_of_le_of_ne h1.2 hlast_pos⟩
      have hinit_sph : QY v∈mS (0 : Fin n→ ℝ) 1:=by
       have hnot_ball : QY v∉mB (0 : Fin n→ ℝ) 1:=fun hball=>by
        have hv_ball : v∈mB (0 : Fin (n+1)→ ℝ) 1:=(Zt v).mpr ⟨hball,hlast_lt⟩
        rw [mBm,dZR] at hv_ball;linarith
       rw [mSm]
       rw [mCm] at hinit_cl;rw [mBm,not_lt] at hnot_ball
       exact le_antisymm hinit_cl hnot_ball
      have hmem:=hI_bd hinit_sph
      rcases sIU.mp hmem with ⟨m',hm'⟩
      rcases sIU.mp hm' with ⟨hm'n,hm''⟩
      rcases sIU.mp hm'' with ⟨c,hc⟩
      rcases sIU.mp hc with ⟨hcI,⟨w,hw,hwx⟩⟩
      refine sIU.mpr ⟨m'+1,sIU.mpr ⟨Nat.succ_lt_succ hm'n,
       sIU.mpr ⟨Sum.inr (k,c),sIU.mpr ⟨?_,?_⟩⟩⟩⟩
      ·exact Finset.mem_union_right _ (fMI.mpr ⟨c,hcI,rfl⟩)
      ·refine ⟨Fin.snoc w (QA v),?_,?_⟩
       ·rw [QL]
        refine ⟨by convert hw using 1;ext i;simp [QY],by simpa [QA] using hlast_le⟩
       ·change Xg g k (cwM L m' c
          (QY (Fin.snoc w (QA v))))
         (Q0 ((QA (Fin.snoc w (QA v))+1) / 2))=_
        have h1 : QY (Fin.snoc w (QA v))=w:=by ext i;simp [QY]
        have h2 : QA (Fin.snoc w (QA v))=QA v:=by simp [QA]
        rw [h1,h2,hwx];rfl
 ·
  intro A _ hA
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (SeqTelRel (fun _=>g)) ⁻¹' A)ᶜ
  rw [isOpen_compl_iff,isClosed_sigma_iff]
  intro k
  refine Q29 _ fun m β=>?_
  let S : Set (mCB (0 : Fin (m+1)→ ℝ) 1) :=
   (fun v : mCB (0 : Fin (m+1)→ ℝ) 1=>Q06 g m k β v.1) ⁻¹' A
  have hvert_cont : Continuous (fun v : mCB (0 : Fin (m+1)→ ℝ) 1=>Q06 g m k β v.1):=by
   have hinit_cont : Continuous (fun v : mCB (0 : Fin (m+1)→ ℝ) 1=>QY v.1) :=
    continuous_pi fun i=>(continuous_apply i.castSucc).comp cV
   have hlast_cont : Continuous (fun v : mCB (0 : Fin (m+1)→ ℝ) 1=>QA v.1) :=
    (continuous_apply (Fin.last m)).comp cV
   exact (Q6 (fun _=>g) k).comp
    (((cwCO L m β).comp_continuous hinit_cont
     fun v=>((QL v.1).mp v.2).1).prodMk
     (Q3.comp ((hlast_cont.add cK).div_const 2)))
  have hS_closed : IsClosed S:=by
   have heq : S=(fun v : mCB (0 : Fin (m+1)→ ℝ) 1=>Q06 g m k β v.1) ⁻¹'
     (A∩(Q1p g (m+1) (Sum.inr (k,β))) '' mCB (0 : Fin (m+1)→ ℝ) 1):=by
    ext v;simp only [S,sPe,sIn]
    exact ⟨fun hv=>⟨hv,⟨v.1,v.2,rfl⟩⟩,And.left⟩
   rw [heq];exact (hA (m+1) (Sum.inr (k,β))).preimage hvert_cont
  have : CompactSpace (mCB (0 : Fin (m+1)→ ℝ) 1) :=
   isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let ψ : mCB (0 : Fin (m+1)→ ℝ) 1→ L×uI:=fun v =>
   (cwM L m β (QY v.1),
    Q0 ((QA v.1+1) / 2))
  have hψ_cont : Continuous ψ :=
   ((cwCO L m β).comp_continuous
    (continuous_pi fun i=>(continuous_apply i.castSucc).comp cV)
    fun (v : mCB (0 : Fin (m+1)→ ℝ) 1)=>((QL v.1).mp v.2).1).prodMk
    (Q3.comp ((((continuous_apply (Fin.last m)).comp cV).add cK).div_const 2))
  have himg : IsClosed (ψ '' S):=(hS_closed.isCompact.image hψ_cont).isClosed
  convert himg using 1
  ext ⟨x,t⟩
  simp only [sIn,sPe,Set.mem_prod,sUn,and_true,sIm,Subtype.exists]
  constructor
  ·rintro ⟨hxA,⟨w,hw,hwx⟩⟩
   let v : Fin (m+1)→ ℝ:=Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1)
   have hv_cl : v∈mCB (0 : Fin (m+1)→ ℝ) 1:=by
    rw [QL]
    refine ⟨by convert hw using 1;ext i;simp [v,QY],?_⟩
    change |Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1) (Fin.last m)|≤ 1
    rw [Fin.snoc_last,abs_le];exact ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
   have hψv : ψ ⟨v,hv_cl⟩=(x,t):=by
    apply Prod.ext
    ·change cwM L m β (QY v)=x
     have : QY v=w:=by ext i;simp [v,QY]
     rw [this];exact hwx
    ·apply sEx
     change (Q0 ((QA v+1) / 2) : ℝ)=(t : ℝ)
     have hlv : (QA v+1) / 2=(t : ℝ):=by dsimp only [v,QA];rw [Fin.snoc_last];ring
     rw [hlv,Qd t.2.1 t.2.2]
   refine ⟨v,hv_cl,?_,hψv⟩
   change Xg g k (ψ ⟨v,hv_cl⟩).1 (ψ ⟨v,hv_cl⟩).2∈A
   rw [hψv];exact hxA
  ·rintro ⟨v,hv_cl,hvS,hv_eq⟩
   have hx_eq : cwM L m β (QY v)=x:=cA Prod.fst hv_eq
   have ht_eq : Q0 ((QA v+1) / 2)=t:=cA Prod.snd hv_eq
   refine ⟨?_,⟨QY v,((QL v).mp hv_cl).1,hx_eq⟩⟩
   change Xg g k x t∈A
   rw [← hx_eq,← ht_eq];exact hvS
 ·
  ext z
  simp only [sIU,sUn,iff_true]
  let k:=(Q7 g z).1;let x:=(Q7 g z).2.1;let t:=(Q7 g z).2.2
  obtain ⟨m,hm⟩:=QF (L:=L) x
  rcases sIU.mp hm with ⟨n,hn⟩
  rcases sIU.mp hn with ⟨_,hn'⟩
  rcases sIU.mp hn' with ⟨β,⟨w,hw,hwx⟩⟩
  refine ⟨n+1,Sum.inr (k,β),Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1),?_,?_⟩
  ·rw [QL]
   refine ⟨by convert hw using 1;ext i;simp [QY],?_⟩
   change |Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1) (Fin.last n)|≤ 1
   rw [Fin.snoc_last,abs_le];exact ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
  ·change Xg g k (cwM L n β (QY (Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1))))
    (Q0 ((QA (Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1))+1) / 2))=z
   have h1 : QY (Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1))=w:=by ext i;simp [QY]
   have h2 : (QA (Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1))+1) / 2=(t : ℝ):=by
    dsimp only [QA];rw [Fin.snoc_last];ring
   have h3 : Q0 ((QA (Fin.snoc (α:=fun _=>ℝ) w (2*(t : ℝ) - 1))+1) / 2)=t:=by
    apply sEx;rw [h2,Qd t.2.1 t.2.2]
   rw [h1,h3]
   exact (cA (fun y=>Xg g k y t) hwx).trans (ZE g z)
end
section
def Q4q {L : Type u} [tSp L] (g : C(L,L)) :
  C(Q5 g,Q5 g) :=
 XG (fun _=>g)
  (fun k p=>Xg g (k+1) (g p.1) p.2)
  (fun k=>(Q6 (fun _=>g) (k+1)).comp ((g.continuous.comp cF).prodMk cS))
  (fun k x=>XE g (k+1) (g x))
lemma Q0o {L : Type u} [tSp L] (g : C(L,L)) :
  Nonempty (cH (Q4q g) (cId (Q5 g))):=by
 let F (k : ℕ) (q : uI×(L×uI)) : Q5 g :=
  let u:=q.1;let x:=q.2.1;let t:=q.2.2
  let s : ℝ:=(t : ℝ)+(1 - (u : ℝ))
  if s≤ 1 then Xg g k x (Q0 s) else Xg g (k+1) (g x) (Q0 (s - 1))
 have hF_cont : ∀ k,Continuous (F k):=fun k=>by
  have hs : Continuous (fun q : uI×(L×uI)=>(q.2.2 : ℝ)+(1 - (q.1 : ℝ))) :=
   (cV.comp (cS.comp cS)).add
    (cK.sub (cV.comp cF))
  have hf1 : Continuous (fun q : uI×(L×uI) =>
    Xg g k q.2.1 (Q0 ((q.2.2 : ℝ)+(1 - (q.1 : ℝ))))) :=
   (Q6 (fun _=>g) k).comp ((cF.comp cS).prodMk (Q3.comp hs))
  have hf2 : Continuous (fun q : uI×(L×uI) =>
    Xg g (k+1) (g q.2.1) (Q0 (((q.2.2 : ℝ)+(1 - (q.1 : ℝ))) - 1))) :=
   (Q6 (fun _=>g) (k+1)).comp
    ((g.continuous.comp (cF.comp cS)).prodMk
     (Q3.comp (hs.sub cK)))
  exact Continuous.if_le hf1 hf2 hs cK fun q hq=>by
   have h1 : Q0 ((q.2.2 : ℝ)+(1 - (q.1 : ℝ)))=1:=Q2 (by linarith)
   have h0 : Q0 (((q.2.2 : ℝ)+(1 - (q.1 : ℝ))) - 1)=0:=Q4 (by linarith)
   rw [h1,h0,XE]
 have hF_glue : ∀ k u x,F k (u,x,1)=F (k+1) (u,g x,0):=fun k u x=>by
  dsimp only [F]
  have hle2 : ((0 : uI) : ℝ)+(1 - (u : ℝ))≤ 1:=by change (0 : ℝ)+(1 - (u : ℝ))≤ 1;linarith [u.2.1]
  rw [if_pos hle2]
  by_cases hu1 : (u : ℝ)=1
  ·have hle1 : ((1 : uI) : ℝ)+(1 - (u : ℝ))≤ 1:=by change (1 : ℝ)+(1 - (u : ℝ))≤ 1;linarith
   rw [if_pos hle1]
   have hc1 : Q0 (((1 : uI) : ℝ)+(1 - (u : ℝ)))=1 :=
    Q2 (by change (1 : ℝ)≤ 1+(1 - (u : ℝ));linarith)
   have hc0 : Q0 (((0 : uI) : ℝ)+(1 - (u : ℝ)))=0 :=
    Q4 (by change (0 : ℝ)+(1 - (u : ℝ))≤ 0;linarith)
   rw [hc1,hc0,XE]
  ·have hgt : ¬ (((1 : uI) : ℝ)+(1 - (u : ℝ))≤ 1):=by
    change ¬ ((1 : ℝ)+(1 - (u : ℝ))≤ 1);linarith [lt_of_le_of_ne u.2.2 hu1]
   rw [if_neg hgt]
   congr 1;apply cA Q0
   change (1 : ℝ)+(1 - (u : ℝ)) - 1=0+(1 - (u : ℝ));ring
 refine ⟨
  {toFun:=QX (fun _=>g) F hF_glue
   continuous_toFun:=QB (fun _=>g) F hF_cont hF_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change F k (0,x,t)=Xg g (k+1) (g x) t
    dsimp only [F]
    by_cases ht0 : (t : ℝ)=0
    ·have hle : (t : ℝ)+(1 - ((0 : uI) : ℝ))≤ 1:=by
      change (t : ℝ)+(1 - (0 : ℝ))≤ 1;linarith
     rw [if_pos hle]
     have hc1 : Q0 ((t : ℝ)+(1 - ((0 : uI) : ℝ)))=1 :=
      Q2 (by change (1 : ℝ)≤ (t : ℝ)+(1 - 0);linarith)
     have ht0' : t=0:=sEx ht0
     rw [hc1,ht0',XE]
    ·have hgt : ¬ ((t : ℝ)+(1 - ((0 : uI) : ℝ))≤ 1):=by
      change ¬ ((t : ℝ)+(1 - (0 : ℝ))≤ 1);linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht0)]
     rw [if_neg hgt]
     congr 1;apply sEx
     have heq : (t : ℝ)+(1 - ((0 : uI) : ℝ)) - 1=(t : ℝ):=by
      change (t : ℝ)+(1 - (0 : ℝ)) - 1=(t : ℝ);ring
     rw [heq,Qd t.2.1 t.2.2]
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change F k (1,x,t)=Xg g k x t
    dsimp only [F]
    have hle : (t : ℝ)+(1 - ((1 : uI) : ℝ))≤ 1:=by
     change (t : ℝ)+(1 - (1 : ℝ))≤ 1;linarith [t.2.2]
    rw [if_pos hle];congr 1;apply sEx
    have heq : (t : ℝ)+(1 - ((1 : uI) : ℝ))=(t : ℝ):=by
     change (t : ℝ)+(1 - (1 : ℝ))=(t : ℝ);ring
    rw [heq,Qd t.2.1 t.2.2] }⟩
def X1 {L : Type u} [tSp L] {f g : C(L,L)}
  (H : cH f g) : C(Q5 f,Q5 g) :=
 XG (fun _=>f)
  (fun k p =>
   if (p.2 : ℝ)≤ 1 / 2 then Xg g k p.1 (Q0 (2*(p.2 : ℝ)))
   else Xg g (k+1) (H (Q0 (2 - 2*(p.2 : ℝ)),p.1)) 0)
  (fun k =>
   Continuous.if_le
    ((Q6 (fun _=>g) k).comp
     (cF.prodMk (Q3.comp (cK.mul (cV.comp cS)))))
    ((Q6 (fun _=>g) (k+1)).comp
     ((H.continuous.comp ((Q3.comp (cK.sub (cK.mul (cV.comp cS)))).prodMk cF)).prodMk
      cK))
    (cV.comp cS) cK fun p hp=>by
     have h1 : Q0 (2*(p.2 : ℝ))=1:=Q2 (by linarith)
     have h2 : Q0 (2 - 2*(p.2 : ℝ))=1:=Q2 (by linarith)
     rw [h1,h2,H.apply_one,XE])
  (fun k x=>by
   rw [if_neg (by change ¬ ((1 : ℝ)≤ 1 / 2);norm_num),
    if_pos (by change (0 : ℝ)≤ 1 / 2;norm_num)]
   have h0 : Q0 (2 - 2*((1 : uI) : ℝ))=0 :=
    Q4 (by change 2 - 2*(1 : ℝ)≤ 0;norm_num)
   have h0' : Q0 (2*((0 : uI) : ℝ))=0 :=
    Q4 (by change 2*(0 : ℝ)≤ 0;norm_num)
   rw [h0,h0',H.apply_zero])
lemma ZH {L : Type u} [tSp L] {f g : C(L,L)}
  (H : cH f g) :
  Nonempty (cH ((X1 H.symm).comp (X1 H))
   (cId (Q5 f))):=by
 let FA (k : ℕ) (q : uI×(L×uI)) : Q5 f :=
  let u:=q.1;let x:=q.2.1;let t:=q.2.2
  if (t : ℝ)≤ 1 / 4 then Xg f k x (Q0 (4*(t : ℝ)))
  else if (t : ℝ)≤ 1 / 2 then Xg f (k+1) (H (Q0 ((1 - (u : ℝ))*(4*(t : ℝ) - 1)),x)) 0
  else Xg f (k+1) (H (Q0 ((1 - (u : ℝ))*(2 - 2*(t : ℝ))),x)) 0
 have hFA_cont : ∀ k,Continuous (FA k):=fun k=>by
  have hu : Continuous (fun q : uI×(L×uI)=>(q.1 : ℝ)) :=
   cV.comp cF
  have hx : Continuous (fun q : uI×(L×uI)=>q.2.1) :=
   cF.comp cS
  have ht : Continuous (fun q : uI×(L×uI)=>(q.2.2 : ℝ)) :=
   cV.comp (cS.comp cS)
  have hf1 : Continuous (fun q : uI×(L×uI) =>
    Xg f k q.2.1 (Q0 (4*(q.2.2 : ℝ)))) :=
   (Q6 (fun _=>f) k).comp (hx.prodMk (Q3.comp (cK.mul ht)))
  have hf2 : Continuous (fun q : uI×(L×uI) =>
    Xg f (k+1) (H (Q0 ((1 - (q.1 : ℝ))*(4*(q.2.2 : ℝ) - 1)),q.2.1)) 0) :=
   (Q6 (fun _=>f) (k+1)).comp
    ((H.continuous.comp ((Q3.comp ((cK.sub hu).mul
     ((cK.mul ht).sub cK))).prodMk hx)).prodMk cK)
  have hf3 : Continuous (fun q : uI×(L×uI) =>
    Xg f (k+1) (H (Q0 ((1 - (q.1 : ℝ))*(2 - 2*(q.2.2 : ℝ))),q.2.1)) 0) :=
   (Q6 (fun _=>f) (k+1)).comp
    ((H.continuous.comp ((Q3.comp ((cK.sub hu).mul
     (cK.sub (cK.mul ht)))).prodMk hx)).prodMk cK)
  have hg23 : Continuous (fun q : uI×(L×uI) =>
    if (q.2.2 : ℝ)≤ 1 / 2 then Xg f (k+1) (H (Q0 ((1 - (q.1 : ℝ))*(4*(q.2.2 : ℝ) - 1)),q.2.1)) 0
    else Xg f (k+1) (H (Q0 ((1 - (q.1 : ℝ))*(2 - 2*(q.2.2 : ℝ))),q.2.1)) 0) :=
   Continuous.if_le hf2 hf3 ht cK fun q hq=>by
    congr 1;apply cA H;refine Prod.ext (cA Q0 ?_) rfl
    rw [hq];ring
  exact Continuous.if_le hf1 hg23 ht cK fun q hq=>by
   rw [if_pos (by linarith)]
   have h1 : Q0 (4*(q.2.2 : ℝ))=1:=Q2 (by linarith)
   have h0 : Q0 ((1 - (q.1 : ℝ))*(4*(q.2.2 : ℝ) - 1))=0 :=
    Q4 (by rw [hq];norm_num)
   rw [h1,h0,H.apply_zero,XE]
 have hFA_glue : ∀ k u x,FA k (u,x,1)=FA (k+1) (u,f x,0):=fun k u x=>by
  dsimp only [FA]
  rw [if_neg (by change ¬ ((1 : ℝ)≤ 1 / 4);norm_num),
   if_neg (by change ¬ ((1 : ℝ)≤ 1 / 2);norm_num),
   if_pos (by change (0 : ℝ)≤ 1 / 4;norm_num)]
  have h0a : Q0 ((1 - (u : ℝ))*(2 - 2*((1 : uI) : ℝ)))=0 :=
   Q4 (by change (1 - (u : ℝ))*(2 - 2*1)≤ 0;linarith)
  have h0b : Q0 (4*((0 : uI) : ℝ))=0 :=
   Q4 (by change 4*(0 : ℝ)≤ 0;norm_num)
  rw [h0a,h0b,H.apply_zero]
 let midMap : C(Q5 f,Q5 f) :=
  XG (fun _=>f)
   (fun k p=>Xg f k p.1 (Q0 (4*(p.2 : ℝ))))
   (fun k=>(Q6 (fun _=>f) k).comp
    (cF.prodMk (Q3.comp (cK.mul (cV.comp cS)))))
   (fun k x=>by
    have h1 : Q0 (4*((1 : uI) : ℝ))=1:=Q2 (by change (1 : ℝ)≤ 4*1;norm_num)
    have h0 : Q0 (4*((0 : uI) : ℝ))=0:=Q4 (by change 4*(0 : ℝ)≤ 0;norm_num)
    rw [h1,h0,XE])
 let HA : cH ((X1 H.symm).comp (X1 H)) midMap :=
  {toFun:=QX (fun _=>f) FA hFA_glue
   continuous_toFun:=QB (fun _=>f) FA hFA_cont hFA_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change FA k (0,x,t)=X1 H.symm (X1 H (Xg f k x t))
    dsimp only [FA,X1]
    by_cases h14 : (t : ℝ)≤ 1 / 4
    ·have h12 : (t : ℝ)≤ 1 / 2:=by linarith
     rw [if_pos h14,Zo,if_pos h12,Zo]
     have hcl2 : (Q0 (2*(t : ℝ)) : ℝ)=2*(t : ℝ):=Qd (by linarith [t.2.1]) (by linarith)
     rw [if_pos (by rw [hcl2];linarith)]
     congr 1;apply cA Q0;rw [hcl2];ring
    ·rw [if_neg h14]
     by_cases h12 : (t : ℝ)≤ 1 / 2
     ·rw [if_pos h12,Zo,if_pos h12,Zo]
      have hcl2 : (Q0 (2*(t : ℝ)) : ℝ)=2*(t : ℝ):=Qd (by linarith [t.2.1]) (by linarith)
      rw [if_neg (by rw [hcl2];linarith)]
      congr 1;change H _=H (unitInterval.symm (Q0 (2 - 2*(Q0 (2*(t : ℝ)) : ℝ))),x)
      apply cA H;refine Prod.ext (sEx ?_) rfl
      rw [hcl2]
      have hL : (1 - ((0 : uI) : ℝ))*(4*(t : ℝ) - 1)=4*(t : ℝ) - 1:=by
       change (1 - (0 : ℝ))*(4*(t : ℝ) - 1)=_;ring
      rw [hL,Qd (by linarith) (by linarith)]
      change 4*(t : ℝ) - 1=1 - (Q0 (2 - 2*(2*(t : ℝ))) : ℝ)
      rw [Qd (by linarith) (by linarith)];ring
     ·rw [if_neg h12,Zo,if_neg h12,Zo]
      rw [if_pos (by change (0 : ℝ)≤ 1 / 2;norm_num)]
      have h0 : Q0 (2*((0 : uI) : ℝ))=0:=Q4 (by change 2*(0 : ℝ)≤ 0;norm_num)
      rw [h0]
      congr 1;apply cA H;refine Prod.ext (cA Q0 ?_) rfl
      change (1 - (0 : ℝ))*(2 - 2*(t : ℝ))=2 - 2*(t : ℝ);ring
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change FA k (1,x,t)=Xg f k x (Q0 (4*(t : ℝ)))
    dsimp only [FA]
    by_cases h14 : (t : ℝ)≤ 1 / 4
    ·rw [if_pos h14]
    ·rw [if_neg h14]
     have hcl1 : Q0 (4*(t : ℝ))=1:=Q2 (by linarith)
     rw [hcl1,XE]
     split_ifs
     ·have h0 : Q0 ((1 - ((1 : uI) : ℝ))*(4*(t : ℝ) - 1))=0 :=
       Q4 (by change (1 - (1 : ℝ))*_≤ 0;norm_num)
      rw [h0,H.apply_zero]
     ·have h0 : Q0 ((1 - ((1 : uI) : ℝ))*(2 - 2*(t : ℝ)))=0 :=
       Q4 (by change (1 - (1 : ℝ))*_≤ 0;norm_num)
      rw [h0,H.apply_zero] }
 let FB (k : ℕ) (q : uI×(L×uI)) : Q5 f :=
  Xg f k q.2.1 ⟨(1 - (q.1 : ℝ))*(Q0 (4*(q.2.2 : ℝ)) : ℝ)+(q.1 : ℝ)*(q.2.2 : ℝ),
   add_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) (Q0 _).2.1) (mul_nonneg q.1.2.1 q.2.2.2.1),
   by nlinarith [q.1.2.1,q.1.2.2,(Q0 (4*(q.2.2 : ℝ))).2.2,q.2.2.2.2]⟩
 have hFB_cont : ∀ k,Continuous (FB k):=fun k =>
  (Q6 (fun _=>f) k).comp
   ((cF.comp cS).prodMk
    (cMk
     (((cK.sub (cV.comp cF)).mul
      (cV.comp (Q3.comp (cK.mul (cV.comp (cS.comp cS)))))).add
      ((cV.comp cF).mul (cV.comp (cS.comp cS)))) _))
 have hFB_glue : ∀ k u x,FB k (u,x,1)=FB (k+1) (u,f x,0):=fun k u x=>by
  dsimp only [FB]
  have h1 : (⟨(1 - (u : ℝ))*(Q0 (4*((1 : uI) : ℝ)) : ℝ)+(u : ℝ)*((1 : uI) : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (Q0 _).2.1) (mul_nonneg u.2.1 (1 : uI).2.1),
    by nlinarith [u.2.1,u.2.2,(Q0 (4*((1 : uI) : ℝ))).2.2,(1 : uI).2.2]⟩ : uI)=1:=by
   apply sEx
   have hc : Q0 (4*((1 : uI) : ℝ))=1:=Q2 (by change (1 : ℝ)≤ 4*1;norm_num)
   change (1 - (u : ℝ))*(Q0 (4*((1 : uI) : ℝ)) : ℝ)+(u : ℝ)*((1 : uI) : ℝ)=1
   rw [hc];change (1 - (u : ℝ))*(1 : ℝ)+(u : ℝ)*1=1;ring
  have h0 : (⟨(1 - (u : ℝ))*(Q0 (4*((0 : uI) : ℝ)) : ℝ)+(u : ℝ)*((0 : uI) : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (Q0 _).2.1) (mul_nonneg u.2.1 (0 : uI).2.1),
    by nlinarith [u.2.1,u.2.2,(Q0 (4*((0 : uI) : ℝ))).2.2,(0 : uI).2.2]⟩ : uI)=0:=by
   apply sEx
   have hc : Q0 (4*((0 : uI) : ℝ))=0:=Q4 (by change 4*(0 : ℝ)≤ 0;norm_num)
   change (1 - (u : ℝ))*(Q0 (4*((0 : uI) : ℝ)) : ℝ)+(u : ℝ)*((0 : uI) : ℝ)=0
   rw [hc];change (1 - (u : ℝ))*(0 : ℝ)+(u : ℝ)*0=0;ring
  exact (cA (Xg f k x) h1).trans ((XE f k x).trans (cA (Xg f (k+1) (f x)) h0.symm))
 let HB : cH midMap (cId (Q5 f)) :=
  {toFun:=QX (fun _=>f) FB hFB_glue
   continuous_toFun:=QB (fun _=>f) FB hFB_cont hFB_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change FB k (0,x,t)=Xg f k x (Q0 (4*(t : ℝ)))
    dsimp only [FB];congr 1;apply sEx
    change (1 - (0 : ℝ))*(Q0 (4*(t : ℝ)) : ℝ)+(0 : ℝ)*(t : ℝ)=_;ring
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change FB k (1,x,t)=Xg f k x t
    dsimp only [FB];congr 1;apply sEx
    change (1 - (1 : ℝ))*(Q0 (4*(t : ℝ)) : ℝ)+(1 : ℝ)*(t : ℝ)=(t : ℝ);ring }
 exact ⟨HA.trans HB⟩
def Q1c {L : Type u} [tSp L] {f g : C(L,L)}
  (H : cH f g) :
  ContinuousMap.HomotopyEquiv (Q5 f) (Q5 g):=by
 have hss : H.symm.symm=H:=by
  ext ⟨t,x⟩
  change H (unitInterval.symm (unitInterval.symm t),x)=H (t,x)
  rw [unitInterval.symm_symm]
 have hr : ContinuousMap.Homotopic ((X1 H).comp (X1 H.symm))
   (cId (Q5 g)):=by
  have h:=ZH H.symm
  rw [hss] at h
  exact h
 exact ⟨X1 H,X1 H.symm,ZH H,hr⟩
def Q4n {Z L : Type u} [tSp Z] [tSp L]
  (i : C(Z,L)) (r : C(L,Z)) :
  ContinuousMap.HomotopyEquiv (Q5 (i.comp r)) (Q5 (r.comp i)):=by
 let A : C(Q5 (i.comp r),Q5 (r.comp i)) :=
  XG (fun _=>i.comp r)
   (fun k p=>Xg (r.comp i) k (r p.1) p.2)
   (fun k=>(Q6 (fun _=>r.comp i) k).comp ((r.continuous.comp cF).prodMk cS))
   (fun k x=>XE (r.comp i) k (r x))
 let B : C(Q5 (r.comp i),Q5 (i.comp r)) :=
  XG (fun _=>r.comp i)
   (fun k p=>Xg (i.comp r) (k+1) (i p.1) p.2)
   (fun k=>(Q6 (fun _=>i.comp r) (k+1)).comp ((i.continuous.comp cF).prodMk cS))
   (fun k z=>XE (i.comp r) (k+1) (i z))
 have hBA : B.comp A=Q4q (i.comp r):=by
  ext z;refine Quot.inductionOn z fun ⟨k,x,t⟩=>rfl
 have hAB : A.comp B=Q4q (r.comp i):=by
  ext z;refine Quot.inductionOn z fun ⟨k,z,t⟩=>rfl
 exact ⟨A,B,hBA ▸ Q0o (i.comp r),hAB ▸ Q0o (r.comp i)⟩
def Q4w (Z : Type u) [tSp Z] :
  ContinuousMap.HomotopyEquiv (Q5 (cId Z)) Z:=by
 let p : C(Q5 (cId Z),Z) :=
  XG (fun _=>cId Z) (fun _ q=>q.1) (fun _=>cF) (fun _ _=>rfl)
 let s : C(Z,Q5 (cId Z)) :=
  ⟨fun z=>Xg (cId Z) 0 z 0,
   (Q6 (fun _=>cId Z) 0).comp (cI.prodMk cK)⟩
 let ray (z : Z) (h : ℝ) : Q5 (cId Z) :=
  let h':=max 0 h
  let m:=Nat.floor h'
  Xg (cId Z) m z ⟨h' - (m : ℝ),sub_nonneg.mpr (Nat.floor_le (le_max_left 0 h)),
   by linarith [Nat.lt_floor_add_one h']⟩
 have hray_eq : ∀ (z : Z) (m : ℕ) (h : ℝ) (hm1 : (m : ℝ)≤ h) (hm2 : h≤ (m : ℝ)+1),
   ray z h=Xg (cId Z) m z ⟨h - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
  intro z m h hm1 hm2
  have hnn : 0≤ h:=le_trans (Nat.cast_nonneg m) hm1
  have hmax : max 0 h=h:=max_eq_right hnn
  by_cases hlt : h< (m : ℝ)+1
  ·have hfl : Nat.floor (max 0 h)=m:=by rw [hmax];exact (Nat.floor_eq_iff hnn).mpr ⟨hm1,hlt⟩
   dsimp only [ray]
   generalize_proofs hb
   have hstep : ∀ (k : ℕ) (hk : k=m) (hbk : max 0 h - (k : ℝ)∈uI),
     Xg (cId Z) k z ⟨max 0 h - (k : ℝ),hbk⟩ =
      Xg (cId Z) m z ⟨h - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
    rintro _ rfl hbk;congr 1;apply sEx;exact cA (· - _) hmax
   exact hstep _ hfl hb
  ·have heq : h=(m : ℝ)+1:=by linarith
   have hfl : Nat.floor (max 0 h)=m+1:=by rw [hmax,heq,← Nat.cast_succ,Nat.floor_natCast]
   dsimp only [ray]
   generalize_proofs hb
   have hstep : ∀ (k : ℕ) (hk : k=m+1) (hbk : max 0 h - (k : ℝ)∈uI),
     Xg (cId Z) k z ⟨max 0 h - (k : ℝ),hbk⟩ =
      Xg (cId Z) m z ⟨h - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩:=by
    rintro _ rfl hbk
    have h0 : (⟨max 0 h - ((m+1 : ℕ) : ℝ),hbk⟩ : uI)=0:=by
     apply sEx;change max 0 h - ((m+1 : ℕ) : ℝ)=0;rw [hmax,heq,Nat.cast_succ];ring
    have h1 : (⟨h - (m : ℝ),sub_nonneg.mpr hm1,by linarith⟩ : uI)=1:=by
     apply sEx;change h - (m : ℝ)=1;rw [heq];ring
    rw [h0,h1,XE];rfl
   exact hstep _ hfl hb
 have hray_cont : Continuous (fun q : Z×ℝ=>ray q.1 q.2):=by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀,h₀⟩
  let M : ℕ:=Nat.floor (max 0 h₀)+2
  let W : Set (Z×ℝ):={ q | q.2< (M : ℝ) }
  have hW_open : IsOpen W:=isOpen_lt cS cK
  have hq₀W : (z₀,h₀)∈W:=by
   change h₀< (M : ℝ);dsimp only [M];push_cast
   linarith [le_max_right 0 h₀,Nat.lt_floor_add_one (max 0 h₀)]
  have hcont_on : ContinuousOn (fun q : Z×ℝ=>ray q.1 q.2) W:=by
   rw [cDR,continuous_iff_isClosed]
   intro C hC
   let Sneg : Set W:={ q | q.1.2≤ 0 }
   let Sl (m : Fin M) : Set W:={ q | (m.val : ℝ)≤ q.1.2∧q.1.2≤ (m.val : ℝ)+1 }
   have hcov : (W.domRestrict (fun q : Z×ℝ=>ray q.1 q.2)) ⁻¹' C =
     ((W.domRestrict (fun q : Z×ℝ=>ray q.1 q.2)) ⁻¹' C∩Sneg) ∪
     ⋃ m : Fin M,((W.domRestrict (fun q : Z×ℝ=>ray q.1 q.2)) ⁻¹' C∩Sl m):=by
    ext q;simp only [Set.mem_union,sIn,sPe,sIU]
    constructor
    ·intro hq
     by_cases hle0 : q.1.2≤ 0
     ·exact Or.inl ⟨hq,hle0⟩
     ·push Not at hle0
      have hm_lt : Nat.floor q.1.2< M:=by
       have h1 : (Nat.floor q.1.2 : ℝ)< (M : ℝ):=lt_of_le_of_lt (Nat.floor_le (le_of_lt hle0)) q.2
       exact_mod_cast h1
      exact Or.inr ⟨⟨Nat.floor q.1.2,hm_lt⟩,hq,Nat.floor_le (le_of_lt hle0),le_of_lt (Nat.lt_floor_add_one _)⟩
    ·rintro (⟨hq,_⟩ | ⟨_,hq,_⟩) <;> exact hq
   rw [hcov]
   refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun m=>?_)
   ·have hSneg_cl : IsClosed Sneg:=isClosed_le (cS.comp cV) cK
    have heq : (W.domRestrict (fun q : Z×ℝ=>ray q.1 q.2)) ⁻¹' C∩Sneg =
      ((fun q : W=>Xg (cId Z) 0 q.1.1 0) ⁻¹' C)∩Sneg:=by
     ext q;simp only [sIn,sPe]
     have hval : q∈Sneg→ ray q.1.1 q.1.2=Xg (cId Z) 0 q.1.1 0:=fun hq=>by
      dsimp only [ray]
      have hm0 : max 0 q.1.2=0:=max_eq_left hq
      have hfl0 : Nat.floor (max 0 q.1.2)=0:=by rw [hm0,Nat.floor_zero]
      generalize_proofs hb
      have hstep : ∀ (k : ℕ) (hk : k=0) (hbk : max 0 q.1.2 - (k : ℝ)∈uI),
        Xg (cId Z) k q.1.1 ⟨max 0 q.1.2 - (k : ℝ),hbk⟩=Xg (cId Z) 0 q.1.1 0:=by
       rintro _ rfl hbk;congr 1;apply sEx;change max 0 q.1.2 - ((0 : ℕ) : ℝ)=0;rw [hm0,Nat.cast_zero,sub_zero]
      exact hstep _ hfl0 hb
     exact ⟨fun ⟨h1,h2⟩=>⟨by rw [← hval h2];exact h1,h2⟩,fun ⟨h1,h2⟩=>⟨by change ray q.1.1 q.1.2∈C;rw [hval h2];exact h1,h2⟩⟩
    rw [heq]
    exact (hC.preimage ((Q6 (fun _=>cId Z) 0).comp
     ((cF.comp cV).prodMk cK))).inter hSneg_cl
   ·have hSl_cl : IsClosed (Sl m) :=
     (isClosed_le continuous_const (cS.comp cV)).inter
      (isClosed_le (cS.comp cV) cK)
    have heq : (W.domRestrict (fun q : Z×ℝ=>ray q.1 q.2)) ⁻¹' C∩Sl m =
      ((fun q : W=>Xg (cId Z) m.val q.1.1 (Q0 (q.1.2 - (m.val : ℝ)))) ⁻¹' C)∩Sl m:=by
     ext q;simp only [sIn,sPe]
     have hval : q∈Sl m→ ray q.1.1 q.1.2=Xg (cId Z) m.val q.1.1 (Q0 (q.1.2 - (m.val : ℝ))):=fun hq=>by
      rw [hray_eq q.1.1 m.val q.1.2 hq.1 hq.2]
      congr 1;apply sEx
      exact (Qd (sub_nonneg.mpr hq.1) (by linarith [hq.2])).symm
     exact ⟨fun ⟨h1,h2⟩=>⟨by rw [← hval h2];exact h1,h2⟩,fun ⟨h1,h2⟩=>⟨by change ray q.1.1 q.1.2∈C;rw [hval h2];exact h1,h2⟩⟩
    rw [heq]
    exact (hC.preimage ((Q6 (fun _=>cId Z) m.val).comp
     ((cF.comp cV).prodMk
      (Q3.comp ((cS.comp cV).sub cK))))).inter hSl_cl
  exact hcont_on.continuousAt (hW_open.mem_nhds hq₀W)
 let F (k : ℕ) (q : uI×(Z×uI)) : Q5 (cId Z) :=
  ray q.2.1 ((q.1 : ℝ)*((k : ℝ)+(q.2.2 : ℝ)))
 have hF_cont : ∀ k,Continuous (F k):=fun k =>
  hray_cont.comp ((cF.comp cS).prodMk
   ((cV.comp cF).mul
    (cK.add (cV.comp (cS.comp cS)))))
 have hF_glue : ∀ k u z,F k (u,z,1)=F (k+1) (u,z,0):=fun k u z=>by
  dsimp only [F];congr 1
  change (u : ℝ)*((k : ℝ)+(1 : ℝ))=(u : ℝ)*(((k+1 : ℕ) : ℝ)+(0 : ℝ))
  push_cast;ring
 refine ⟨p,s,⟨
  {toFun:=QX (fun _=>cId Z) F hF_glue
   continuous_toFun:=QB (fun _=>cId Z) F hF_cont hF_glue
   map_zero_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change ray x (((0 : uI) : ℝ)*((k : ℝ)+(t : ℝ)))=Xg (cId Z) 0 x 0
    have h0 : ((0 : uI) : ℝ)*((k : ℝ)+(t : ℝ))=0:=by change (0 : ℝ)*_=0;ring
    rw [h0,hray_eq x 0 0 (by norm_num) (by norm_num)]
    congr 1;apply sEx;norm_num
   map_one_left:=fun z=>Quot.inductionOn z fun ⟨k,x,t⟩=>by
    change ray x (((1 : uI) : ℝ)*((k : ℝ)+(t : ℝ)))=Xg (cId Z) k x t
    have h1 : ((1 : uI) : ℝ)*((k : ℝ)+(t : ℝ))=(k : ℝ)+(t : ℝ):=by
     change (1 : ℝ)*_=_;ring
    rw [h1,hray_eq x k ((k : ℝ)+(t : ℝ)) (by linarith [t.2.1]) (by linarith [t.2.2])]
    congr 1;apply sEx;change (k : ℝ)+(t : ℝ) - (k : ℝ)=(t : ℝ);ring }⟩,
  ⟨ContinuousMap.Homotopy.refl _⟩⟩
theorem Q1y {Z : Type u} [tSp Z] (hZ : XH Z) :
  OMA.S_mo_415439.HasCWType Z:=by
 rcases hZ with ⟨E,_,_,W,hW,i₁,r₁,⟨H₁⟩⟩
 obtain ⟨L,_,_,_,φ,ψ,⟨H₂⟩⟩:=Q1v W hW
 let i : C(Z,L):=φ.comp i₁
 let r : C(L,Z):=r₁.comp ψ
 let H2' : cH (r.comp i) (r₁.comp i₁) :=
  {toFun:=fun p=>r₁ (H₂ (p.1,i₁ p.2))
   continuous_toFun:=r₁.continuous.comp (H₂.continuous.comp (cF.prodMk (i₁.continuous.comp cS)))
   map_zero_left:=fun z=>cA r₁ (H₂.apply_zero (i₁ z))
   map_one_left:=fun z=>cA r₁ (H₂.apply_one (i₁ z)) }
 have hri : cH (r.comp i) (cId Z):=H2'.trans H₁
 obtain ⟨g,hg_cell,⟨Hg⟩⟩:=Q1x (i.comp r)
 have hCW : Nonempty (Topology.CWComplex (sU : Set (Q5 g))) :=
  ZZ g hg_cell
 let e1 : ContinuousMap.HomotopyEquiv Z (Q5 (cId Z)):=(Q4w Z).symm
 let e2 : ContinuousMap.HomotopyEquiv (Q5 (cId Z)) (Q5 (r.comp i)) :=
  Q1c hri.symm
 let e3 : ContinuousMap.HomotopyEquiv (Q5 (r.comp i)) (Q5 (i.comp r)) :=
  (Q4n i r).symm
 let e4 : ContinuousMap.HomotopyEquiv (Q5 (i.comp r)) (Q5 g) :=
  Q1c Hg
 exact ⟨TopCat.of (Q5 g),inferInstance,hCW,⟨((e1.trans e2).trans e3).trans e4⟩⟩
theorem preservesFiniteLimits_proof : OMA.S_mo_415439.PreservesFiniteLimits.{u} :=
 ⟨Q47,fun _ _ _ f g hA hB hC =>
  Q1y
   (Q14 f g
    (Zl hA)
    (Zl hB)
    (Zl hC))⟩
end
end
end OMA.MO415439
theorem OMA.solution : type_of% @OMA.S_mo_415439.main :=
  ⟨OMA.MO415439.preservesFiniteLimits_proof, OMA.MO415439.exponentialProperty_proof,
   OMA.MO415439.noSmallConservativeFamily_proof, OMA.MO415439.hasRank_proof⟩
