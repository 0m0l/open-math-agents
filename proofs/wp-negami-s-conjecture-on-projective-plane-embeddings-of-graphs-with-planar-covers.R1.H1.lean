import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

/-!
A drawing in the projective plane lifts along the antipodal cover. Each base
edge gives two edges in the sphere and maps bijectively on neighbors. To
project the finite drawing to the plane, remove its vertices and the midpoint
of an edge. The sphere minus that finite set is path connected, whereas a
drawing covering the sphere would separate the two halves of the chosen edge.
The argument includes disconnected graphs, isolated vertices and empty edge sets.

The classical graph result is due to S. Negami, Enumeration of projective-planar
embeddings of graphs, Discrete Mathematics 62 (1986), 299–306.
https://doi.org/10.1016/j.ejc.2004.02.011 gives Negami's later account in Theorem 1.
-/

-- Credit: @ordinarybob

namespace OMA.NegamiLift

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers Set

private def changeSheet (b i : Bool) : Bool := if b then !i else i

private theorem change_twice (b i : Bool) : changeSheet b (changeSheet b i) = i := by
  cases b <;> cases i <;> rfl

/-- Each base edge either preserves the two sheets or exchanges them. -/
def signedCover {V : Type} (G : SimpleGraph V) (sign : V → V → Bool)
    (sym : ∀ v w, sign v w = sign w v) : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = changeSheet (sign x.1 y.1) x.2
  symm := by
    constructor
    rintro ⟨v,i⟩ ⟨w,j⟩ ⟨adj,eq⟩
    refine ⟨adj.symm,?_⟩
    change i=changeSheet (sign w v) j
    change j=changeSheet (sign v w) i at eq
    rw [←sym v w,eq,change_twice]
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

theorem signed_cover_neighbors {V : Type} (G : SimpleGraph V) (sign : V → V → Bool)
    (sym : ∀ v w, sign v w=sign w v) (x : V × Bool) :
    BijOn Prod.fst ((signedCover G sign sym).neighborSet x) (G.neighborSet x.1) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro y hy z hz he
    apply Prod.ext he
    exact hy.2.trans ((congrArg (fun v => changeSheet (sign x.1 v) x.2) he).trans hz.2.symm)
  · intro v hv
    exact ⟨(v,changeSheet (sign x.1 v) x.2),⟨hv,rfl⟩,rfl⟩

theorem finite_planar_of_signed {V : Type} [Finite V] (G : SimpleGraph V) (sign : V → V → Bool)
    (sym : ∀ v w, sign v w=sign w v)
    (drawing : Embeds (X := EuclideanSpace ℝ (Fin 2)) (signedCover G sign sym)) :
    HasFinitePlanarCover G :=
  ⟨V×Bool,inferInstance,signedCover G sign sym,Prod.fst,drawing,
    fun v => ⟨(v,false),rfl⟩, signed_cover_neighbors G sign sym⟩

/-- A sphere drawing whose vertices and arcs omit the pole is a plane drawing. -/
theorem stereographic_drawing {V : Type} (G : SimpleGraph V) (pole : Sphere)
    (p : V ↪ Sphere) (arc : G.edgeSet → Interval → Sphere)
    (avoidV : ∀ v, p v ≠ pole) (avoidE : ∀ e t, arc e t ≠ pole)
    (edge : ∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      ({arc e leftEnd, arc e rightEnd} : Set Sphere) = p '' {v | v ∈ e.val} ∧
      range (arc e) ∩ range p ⊆ p '' {v | v ∈ e.val})
    (meet : ∀ e f, e ≠ f → range (arc e) ∩ range (arc f) ⊆ p '' {v | v ∈ e.val ∧ v ∈ f.val}) :
    Embeds (X := EuclideanSpace ℝ (Fin 2)) G := by
  let _ : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  let c := stereographic' 2 pole
  have pv (v) : p v ∈ c.source := by simpa [c] using avoidV v
  have av (e t) : arc e t ∈ c.source := by simpa [c] using avoidE e t
  let p' : V ↪ EuclideanSpace ℝ (Fin 2) := ⟨fun v => c (p v),fun v w h => p.injective (c.injOn (pv v) (pv w) h)⟩
  refine ⟨p',fun e t => c (arc e t),fun e => ?_,fun e f ne => ?_⟩
  · obtain ⟨cont,inj,ends,verts⟩ := edge e
    refine ⟨?_,fun t s h => inj (c.injOn (av e t) (av e s) h),?_,?_⟩
    · apply continuousOn_univ.mp
      exact c.continuousOn.comp cont.continuousOn (fun t _ => av e t)
    · have h := congrArg (fun s : Set Sphere => c '' s) ends
      change {c (arc e leftEnd),c (arc e rightEnd)} = (fun v => c (p v)) '' {v | v ∈ e.val}
      simpa only [Set.image_insert_eq,Set.image_singleton,Set.image_image,Function.comp_def] using h
    · rintro z ⟨⟨t,ht⟩,⟨v,hv⟩⟩
      have eq : arc e t = p v := c.injOn (av e t) (pv v) (ht.trans hv.symm)
      obtain ⟨w,ew,hw⟩ := verts ⟨⟨t,rfl⟩,⟨v,eq.symm⟩⟩
      exact ⟨w,ew,(congrArg (fun x => c x) hw).trans ht⟩
  · rintro z ⟨⟨t,ht⟩,⟨s,hs⟩⟩
    have eq : arc e t = arc f s := c.injOn (av e t) (av f s) (ht.trans hs.symm)
    obtain ⟨w,hs',hw⟩ := meet e f ne ⟨⟨t,rfl⟩,⟨s,eq.symm⟩⟩
    exact ⟨w,hs',(congrArg (fun x => c x) hw).trans ht⟩


private noncomputable def sheetTranslate (n : ZMod 2) (x : Sphere) : Sphere := if n=0 then x else -x

private noncomputable instance : AddAction (ZMod 2) Sphere where
  vadd := sheetTranslate
  zero_vadd x := by change sheetTranslate 0 x = x; simp [sheetTranslate]
  add_vadd n m x := by
    change sheetTranslate (n+m) x = sheetTranslate n (sheetTranslate m x)
    have two : ∀ k : ZMod 2, k=0 ∨ k=1 := by decide
    rcases two n with rfl|rfl <;> rcases two m with rfl|rfl <;>
      simp [sheetTranslate,show (1+1 : ZMod 2) = 0 by decide]

private theorem translated (n : ZMod 2) (x : Sphere) : n +ᵥ x = sheetTranslate n x := rfl

private instance : ContinuousConstVAdd (ZMod 2) Sphere where
  continuous_const_vadd n := by
    simp_rw [translated,sheetTranslate]
    by_cases h : n=0
    · simp only [if_pos h]; exact continuous_id
    · simp only [if_neg h]; exact continuous_neg

private instance : ProperlyDiscontinuousVAdd (ZMod 2) Sphere :=
  ⟨fun _ _ => Set.toFinite _⟩

private instance : IsCancelVAdd (ZMod 2) Sphere := by
  apply isCancelVAdd_iff_eq_zero_of_vadd_eq.mpr
  intro n x he
  by_contra ne
  rw [translated,sheetTranslate,if_neg ne] at he
  exact ne_neg_of_mem_unit_sphere ℝ x he.symm

private abbrev quotientProjection : Sphere → ProjectivePlane := Quotient.mk antipodal

/-- The antipodal quotient used in the catalogue statement is a covering map. -/
theorem projective_covering : IsCoveringMap quotientProjection := by
  have quotientMap : Topology.IsQuotientMap quotientProjection := isQuotientMap_quotient_mk'
  apply (quotientMap.isAddQuotientCoveringMap_of_properlyDiscontinuousVAdd (G := ZMod 2) ?_).isCoveringMap
  intro x y
  change Quotient.mk antipodal x = Quotient.mk antipodal y ↔ ∃ n : ZMod 2, n +ᵥ y = x
  rw [Quotient.eq]
  change ((x : Space) = (y : Space) ∨ (x : Space) = -(y : Space)) ↔ _
  constructor
  · rintro (eq|eq)
    · exact ⟨0,by rw [zero_vadd]; exact Subtype.ext eq.symm⟩
    · refine ⟨1,?_⟩
      rw [translated,sheetTranslate,if_neg (by decide : (1:ZMod 2)≠0)]
      exact Subtype.ext eq.symm
  · rintro ⟨n,hn⟩
    by_cases nz : n=0
    · rw [nz,zero_vadd] at hn
      exact Or.inl (congrArg Subtype.val hn.symm)
    · rw [translated,sheetTranslate,if_neg nz] at hn
      exact Or.inr (congrArg Subtype.val hn.symm)

/-- A projective edge arc lifts continuously from either choice of initial point. -/
theorem lift_projective_arc (a : Interval → ProjectivePlane) (ha : Continuous a)
    (x : Sphere) (hx : a leftEnd = quotientProjection x) :
    ∃ b : Interval → Sphere, Continuous b ∧ (∀ t, quotientProjection (b t)=a t) ∧ b leftEnd=x := by
  let γ : C(unitInterval,ProjectivePlane) := ⟨a,ha⟩
  obtain ⟨b,project,initial⟩ := projective_covering.exists_path_lifts γ x hx
  exact ⟨b,b.continuous,fun t => congrFun project t,initial⟩


/-- Deleting finitely many points, including the chosen projection pole,
leaves a path-connected subset of the two-sphere. -/
theorem sphere_finite_complement (F : Set Sphere) (hF : F.Finite) (pole : Sphere) (hp : pole ∈ F) :
    IsPathConnected Fᶜ := by
  let _ : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  let c := stereographic' 2 pole
  let T := c '' (F ∩ c.source)
  have fin : T.Finite := (hF.inter_of_left _).image _
  have rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have path := fin.countable.isPathConnected_compl_of_one_lt_rank rank
  have target (y : EuclideanSpace ℝ (Fin 2)) : y ∈ c.target := by simp [c]
  have eq : c.symm '' Tᶜ = Fᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ hx
      exact hy ⟨c.symm y,⟨hx,c.map_target (target y)⟩,c.right_inv (target y)⟩
    · intro hx
      have src : x ∈ c.source := by
        have ne : x≠pole := fun eq => hx (eq ▸ hp)
        simpa [c] using ne
      refine ⟨c x,?_,c.left_inv src⟩
      rintro ⟨z,⟨hz,hzsrc⟩,equal⟩
      exact hx ((c.injOn hzsrc src equal) ▸ hz)
  rw [←eq]
  exact path.image' (c.continuousOn_symm.mono (fun y _ => target y))


/-- One edge already suffices to see that a finite crossing-free sphere
drawing omits a point. Remove the vertices and the midpoint of that edge.
If the drawing covered the sphere, the two halves would disconnect what is left. -/
theorem drawing_omits_with_edge {V : Type} [Finite V] (G : SimpleGraph V) (e : G.edgeSet)
    (p : V ↪ Sphere) (arc : G.edgeSet → Interval → Sphere)
    (edge : ∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      ({arc e leftEnd, arc e rightEnd} : Set Sphere) = p '' {v | v ∈ e.val} ∧
      range (arc e) ∩ range p ⊆ p '' {v | v ∈ e.val})
    (meet : ∀ e f, e ≠ f → range (arc e) ∩ range (arc f) ⊆ p '' {v | v ∈ e.val ∧ v ∈ f.val}) :
    ∃ pole : Sphere, (∀ v, p v ≠ pole) ∧ ∀ f t, arc f t ≠ pole := by
  classical
  let m : Interval := ⟨1/2,by norm_num⟩
  let l : Interval := ⟨1/4,by norm_num⟩
  let r : Interval := ⟨3/4,by norm_num⟩
  let F := insert (arc e m) (range p)
  let A := arc e '' Iic m
  let B := arc e '' Ici m
  let D := ⋃ f : {f : G.edgeSet // f≠e}, range (arc f.val)
  obtain ⟨con,inj,ends,vertices⟩ := edge e
  have cA : IsClosed A := (isClosed_Iic.isCompact.image con).isClosed
  have cB : IsClosed B := (isClosed_Ici.isCompact.image con).isClosed
  have cD : IsClosed D := isClosed_iUnion_of_finite (fun f => (isCompact_range (edge f.val).1).isClosed)
  have fin : F.Finite := (finite_range p).insert _
  have conn := (sphere_finite_complement F fin (arc e m) (mem_insert _ _)).isConnected.isPreconnected
  have outside (t : Interval) (a : t≠leftEnd) (b : t≠rightEnd) (c : t≠m) : arc e t ∈ Fᶜ := by
    rintro (eq|vertex)
    · exact c (inj eq)
    · have inEnds := vertices (show arc e t ∈ range (arc e) ∩ range p from ⟨⟨t,rfl⟩,vertex⟩)
      rw [←ends] at inEnds
      rcases inEnds with eq|eq
      · exact a (inj eq)
      · exact b (inj eq)
  have lo : arc e l ∈ Fᶜ := outside l (by intro h; have := congrArg Subtype.val h; norm_num [l,leftEnd] at this)
    (by intro h; have := congrArg Subtype.val h; norm_num [l,rightEnd] at this)
    (by intro h; have := congrArg Subtype.val h; norm_num [l,m] at this)
  have hi : arc e r ∈ Fᶜ := outside r (by intro h; have := congrArg Subtype.val h; norm_num [r,leftEnd] at this)
    (by intro h; have := congrArg Subtype.val h; norm_num [r,rightEnd] at this)
    (by intro h; have := congrArg Subtype.val h; norm_num [r,m] at this)
  by_contra! covers
  have all : Fᶜ ⊆ A ∪ (B ∪ D) := by
    intro x hx
    have nv : ∀ v, p v≠x := fun v eq => hx (Or.inr ⟨v,eq⟩)
    obtain ⟨f,t,eq⟩ := covers x nv
    subst x
    by_cases same : f=e
    · subst f
      rcases le_total t m with le|le
      · exact Or.inl ⟨t,le,rfl⟩
      · exact Or.inr (Or.inl ⟨t,le,rfl⟩)
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨f,same⟩,⟨t,rfl⟩⟩))
  obtain ⟨x,hx,ha,hb⟩ := isPreconnected_closed_iff.mp conn A (B∪D) cA (cB.union cD) all
    ⟨arc e l,lo,l,by change (1/4:ℝ)≤1/2; norm_num,rfl⟩
    ⟨arc e r,hi,Or.inl ⟨r,by change (1/2:ℝ)≤3/4; norm_num,rfl⟩⟩
  obtain ⟨t,ht,rfl⟩ := ha
  rcases hb with ⟨s,hs,eq⟩|hd
  · have st := inj eq
    have tm : t=m := le_antisymm ht (st ▸ hs)
    exact hx (Or.inl (congrArg (arc e) tm))
  · obtain ⟨f,s,eq⟩ := mem_iUnion.mp hd
    obtain ⟨v,_,ev⟩ := meet e f.val f.property.symm ⟨⟨t,rfl⟩,⟨s,eq⟩⟩
    exact hx (Or.inr ⟨v,ev⟩)


/-- Every finite spherical drawing in the catalogue's arc model
gives a drawing in the ordinary Euclidean plane. -/
theorem plane_of_sphere {V : Type} [Finite V] (G : SimpleGraph V) (drawing : Embeds (X := Sphere) G) :
    Embeds (X := EuclideanSpace ℝ (Fin 2)) G := by
  classical
  obtain ⟨p,arc,edge,meet⟩ := drawing
  rcases isEmpty_or_nonempty G.edgeSet with empty|filled
  · let pole : Sphere := ⟨EuclideanSpace.single (0 : Fin 3) (1:ℝ),by simp⟩
    let _ : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
    let c := stereographic' 2 pole
    have inj : Function.Injective c.symm := by
      intro x y h
      exact c.symm.injOn (by simp [c]) (by simp [c]) h
    let _ : Infinite Sphere := Infinite.of_injective _ inj
    obtain ⟨s,hs⟩ := (finite_range p).exists_notMem
    exact stereographic_drawing G s p arc (fun v he => hs ⟨v,he⟩) (fun f => empty.false f |>.elim) edge meet
  · obtain ⟨s,hv,ha⟩ := drawing_omits_with_edge G filled.some p arc edge meet
    exact stereographic_drawing G s p arc hv ha edge meet


private noncomputable def onSheet (i : Bool) (x : Sphere) : Sphere := if i then -x else x

private theorem q_sheet (i : Bool) (x : Sphere) : quotientProjection (onSheet i x) = quotientProjection x := by
  cases i
  · rfl
  · exact Quotient.sound (Or.inr rfl : antipodal.r (-x) x)

private theorem sheet_after (i j : Bool) (x : Sphere) :
    onSheet i (onSheet j x) = onSheet (changeSheet j i) x := by
  cases i <;> cases j <;> simp [onSheet,changeSheet]

private theorem one_of_sheets {x y : Sphere} (h : quotientProjection x = quotientProjection y) :
    ∃ i : Bool, x=onSheet i y := by
  have h' := Quotient.exact h
  change (x : Space)=(y : Space) ∨ (x : Space)=-(y : Space) at h'
  rcases h' with same|opp
  · exact ⟨false,Subtype.ext same⟩
  · exact ⟨true,Subtype.ext opp⟩

private theorem sheet_injective (x : Sphere) : Function.Injective (fun i => onSheet i x) := by
  intro i j eq
  cases i <;> cases j
  · rfl
  · exact (ne_neg_of_mem_unit_sphere ℝ x eq).elim
  · exact (ne_neg_of_mem_unit_sphere ℝ x eq.symm).elim
  · rfl

private noncomputable def liftVertex {V : Type} (p : V ↪ ProjectivePlane) : V × Bool ↪ Sphere where
  toFun x := onSheet x.2 (p x.1).out
  inj' := by
    rintro ⟨v,i⟩ ⟨w,j⟩ eq
    have base := congrArg quotientProjection eq
    simp only [q_sheet] at base
    have point (a : V) : quotientProjection (p a).out = p a := Quotient.out_eq _
    have vw := p.injective ((point v).symm.trans (base.trans (point w)))
    subst w
    exact Prod.ext rfl (sheet_injective _ eq)

private theorem q_vertex {V : Type} (p : V ↪ ProjectivePlane) (v : V × Bool) :
    quotientProjection (liftVertex p v) = p v.1 := (q_sheet _ _).trans (Quotient.out_eq _)

private theorem saturation {V : Type} (p : V ↪ ProjectivePlane) {x : Sphere} (h : quotientProjection x ∈ range p) :
    x ∈ range (liftVertex p) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨i,eq⟩ := one_of_sheets (hv.symm.trans (Quotient.out_eq (p v)).symm)
  exact ⟨(v,i),eq.symm⟩

private theorem ordered_ends {V : Type} {G : SimpleGraph V} (p : V ↪ ProjectivePlane)
    (e : G.edgeSet) (a : Interval → ProjectivePlane) (inj : Function.Injective a)
    (ends : ({a leftEnd,a rightEnd} : Set ProjectivePlane)=p '' {v | v∈e.val}) :
    ∃ v w, a leftEnd=p v ∧ a rightEnd=p w ∧ e.val=s(v,w) := by
  have left : a leftEnd ∈ p '' {v | v∈e.val} := ends ▸ (by simp)
  have right : a rightEnd ∈ p '' {v | v∈e.val} := ends ▸ (by simp)
  obtain ⟨v,vin,ev⟩ := left
  obtain ⟨w,win,ew⟩ := right
  have distinct : v≠w := by
    rintro rfl
    have bad := congrArg Subtype.val (inj (ev.symm.trans ew))
    norm_num [leftEnd,rightEnd] at bad
  exact ⟨v,w,ev.symm,ew.symm,(Sym2.mem_and_mem_iff distinct).mp ⟨vin,win⟩⟩


private noncomputable def baseSign {V : Type} (G : SimpleGraph V) (s : G.edgeSet → Bool)
    (v w : V) : Bool := by
  classical
  exact if h : G.Adj v w then s ⟨s(v,w),h⟩ else false

private theorem baseSign_sym {V : Type} (G : SimpleGraph V) (s : G.edgeSet → Bool)
    (v w : V) : baseSign G s v w = baseSign G s w v := by
  classical
  by_cases h : G.Adj v w
  · simp only [baseSign,dif_pos h,dif_pos h.symm]
    exact congrArg s (Subtype.ext Sym2.eq_swap)
  · have rev : ¬G.Adj w v := fun hr => h hr.symm
    simp [baseSign,h,rev]

private theorem signed_edge_cases {V : Type} (G : SimpleGraph V) (s : G.edgeSet → Bool)
    (a b : G.edgeSet → V) (ab : ∀ e, e.val=s(a e,b e))
    (h : (signedCover G (baseSign G s) (baseSign_sym G s)).edgeSet) :
    ∃ e i, h.val=s((a e,i),(b e,changeSheet (s e) i)) := by
  classical
  rcases h with ⟨h,adj⟩
  induction h using Sym2.ind with | h x y =>
    rcases x with ⟨v,i⟩
    rcases y with ⟨w,j⟩
    change G.Adj v w ∧ j=changeSheet (baseSign G s v w) i at adj
    let e : G.edgeSet := ⟨s(v,w),adj.1⟩
    have sj : j=changeSheet (s e) i := by simpa only [baseSign,dif_pos adj.1,e] using adj.2
    have orient : (v,w)=(a e,b e) ∨ (v,w)=(b e,a e) :=
      Sym2.mk_eq_mk_iff.mp (ab e)
    rcases orient with eq|eq
    · refine ⟨e,i,?_⟩
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      change s((v,i),(w,j))=_
      rw [show v=a e from fst,show w=b e from snd,sj]
    · refine ⟨e,j,?_⟩
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      have si : i=changeSheet (s e) j := by rw [sj,change_twice]
      change s((v,i),(w,j))=_
      rw [show v=b e from fst,show w=a e from snd,si]
      exact Sym2.eq_swap


/-- Pull the drawing back along the antipodal covering; stereographic projection
then sends the lifted finite graph into the plane. -/
theorem projective_to_planar_cover {V : Type} [Finite V] (G : SimpleGraph V)
    (draw : Embeds (X := ProjectivePlane) G) : HasFinitePlanarCover G := by
  classical
  obtain ⟨p,arc,edges,meet⟩ := draw
  choose a b left right ab using fun e => ordered_ends p e (arc e) (edges e).2.1 (edges e).2.2.1
  have lifted (e : G.edgeSet) := lift_projective_arc (arc e) (edges e).1 (p (a e)).out
    ((left e).trans (Quotient.out_eq _).symm)
  choose β cont proj initial using lifted
  have endpoint (e : G.edgeSet) : ∃ i : Bool, β e rightEnd = onSheet i (p (b e)).out :=
    one_of_sheets (((proj e rightEnd).trans (right e)).trans (Quotient.out_eq _).symm)
  choose sign last using endpoint
  let H := signedCover G (baseSign G sign) (baseSign_sym G sign)
  choose base label rep using fun h : H.edgeSet => signed_edge_cases G sign a b ab h
  let L (h : H.edgeSet) := (a (base h),label h)
  let R (h : H.edgeSet) := (b (base h),changeSheet (sign (base h)) (label h))
  let curve (h : H.edgeSet) (t : Interval) := onSheet (label h) (β (base h) t)
  let point := liftVertex p
  have qcurve (h t) : quotientProjection (curve h t)=arc (base h) t :=
    (q_sheet _ _).trans (proj _ _)
  have start (h) : curve h leftEnd = point (L h) := by
    change onSheet _ (β _ leftEnd) = onSheet _ _
    rw [initial]
  have finish (h) : curve h rightEnd = point (R h) := by
    change onSheet _ (β _ rightEnd) = onSheet _ _
    rw [last,sheet_after]
  have memb (h : H.edgeSet) (v : V × Bool) : v ∈ h.val ↔ v=L h ∨ v=R h := by
    rw [rep h,Sym2.mem_iff]
  have ends (h : H.edgeSet) : ({curve h leftEnd,curve h rightEnd} : Set Sphere) =
      point '' {v | v ∈ h.val} := by
    have pair : {v | v∈h.val} = ({L h,R h} : Set (V×Bool)) := Set.ext (memb h)
    rw [pair,Set.image_insert_eq,Set.image_singleton,start,finish]
  have vertex (h : H.edgeSet) : range (curve h) ∩ range point ⊆ point '' {v | v∈h.val} := by
    rintro x ⟨⟨t,rfl⟩,⟨v,hv⟩⟩
    have projected : p v.1 = arc (base h) t :=
      (q_vertex p v).symm.trans ((congrArg quotientProjection hv).trans (qcurve h t))
    have atEnd := (edges (base h)).2.2.2
      (show arc (base h) t ∈ range (arc (base h)) ∩ range p from ⟨⟨t,rfl⟩,⟨v.1,projected⟩⟩)
    rw [←(edges (base h)).2.2.1] at atEnd
    rw [←ends]
    rcases atEnd with eq|eq
    · exact Or.inl (congrArg (curve h) ((edges _).2.1 eq))
    · exact Or.inr (congrArg (curve h) ((edges _).2.1 eq))
  have spherical : Embeds (X := Sphere) H := by
    refine ⟨point,curve,fun h => ⟨?_,?_,ends h,vertex h⟩,?_⟩
    · cases s : label h
      · simpa only [curve,s,onSheet,Bool.false_eq_true,if_false] using cont (base h)
      · simp only [curve,s,onSheet,if_true]
        exact continuous_neg.comp (cont (base h))
    · intro t u eq
      exact (edges _).2.1 ((qcurve h t).symm.trans ((congrArg quotientProjection eq).trans (qcurve h u)))
    · intro h k different
      rintro x ⟨⟨t,rfl⟩,⟨u,eq⟩⟩
      have projected : arc (base k) u = arc (base h) t :=
        (qcurve k u).symm.trans ((congrArg quotientProjection eq).trans (qcurve h t))
      by_cases same : base k = base h
      · rw [same] at projected
        have time := (edges _).2.1 projected
        subst u
        change onSheet (label k) (β (base k) t) = onSheet (label h) (β (base h) t) at eq
        rw [same] at eq
        have sheets := sheet_injective _ eq
        apply False.elim (different (Subtype.ext ?_))
        rw [rep h,rep k,same,sheets]
      · obtain ⟨v,_,ev⟩ := meet (base h) (base k) (Ne.symm same)
          (show arc (base h) t ∈ range (arc (base h)) ∩ range (arc (base k)) from
            ⟨⟨t,rfl⟩,⟨u,projected⟩⟩)
        have hit := saturation p (show quotientProjection (curve h t) ∈ range p from ⟨v,ev.trans (qcurve h t).symm⟩)
        obtain ⟨w,hw⟩ := hit
        obtain ⟨v₁,h₁,e₁⟩ := vertex h ⟨⟨t,rfl⟩,⟨w,hw⟩⟩
        obtain ⟨v₂,h₂,e₂⟩ := vertex k ⟨⟨u,eq⟩,⟨w,hw⟩⟩
        have same₁ := point.injective (e₁.trans hw.symm)
        have same₂ := point.injective (e₂.trans hw.symm)
        exact ⟨w,⟨same₁ ▸ h₁,same₂ ▸ h₂⟩,hw⟩
  exact finite_planar_of_signed G _ _ (plane_of_sphere H spherical)

end OMA.NegamiLift

theorem OMA.solution : OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1.H1 := by
  intro V _ G drawing
  exact OMA.NegamiLift.projective_to_planar_cover G drawing
