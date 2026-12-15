import OMAStatements.S_mo_401325
import Mathlib
open OMA.S_mo_401325 Set Topology Filter
noncomputable section
namespace OMA_Helpers

set_option maxHeartbeats 1200000 in
lemma group_trivial (H : Subgroup U₂) (hH : LocalGroup H)
    (free : ∀ (g : H) (v : V), v ≠ 0 → g.val v = v → g = 1) : H = ⊥ := by
  obtain ⟨fin,S,T,hst,⟨e⟩⟩ := hH
  haveI := Finite.of_equiv H e.toEquiv
  haveI : Finite S := Finite.of_injective (fun a : S => (a,(1 : T))) (fun _ _ h => congrArg Prod.fst h)
  haveI : Finite T := Finite.of_injective (fun b : T => ((1 : S),b)) (fun _ _ h => congrArg Prod.snd h)
  by_cases hs : Nat.card S = 1
  · haveI := (Nat.card_eq_one_iff_unique.mp hs).1
    haveI := (Nat.card_eq_one_iff_unique.mp (hst.symm.trans hs)).1
    exact eq_bot_iff.mpr fun g hg => congrArg Subtype.val
      (e.injective (Subsingleton.elim (e ⟨g,hg⟩) (e 1)))
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd hs
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hps
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' p (hst ▸ hps : p ∣ Nat.card T)
  let A := e.symm (a,1)
  let B := e.symm (1,b)
  have comm : A * B = B * A := by simp [A,B,← map_mul]
  let f : Module.End ℂ V := A.val.toLinearEquiv.toLinearMap
  let g : Module.End ℂ V := B.val.toLinearEquiv.toLinearMap
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  let W := f.eigenspace c
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hc
  have inv : ∀ x ∈ W, g x ∈ W := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [show f (g x) = g (f x) from congrArg (fun h : H => h.val x) comm,
      Module.End.mem_eigenspace_iff.mp hx, map_smul]
  obtain ⟨d,hd⟩ := Module.End.exists_eigenvalue (g.restrict inv : Module.End ℂ W)
  obtain ⟨v,hv,hne⟩ := hd.exists_hasEigenvector
  have hv0 : v.val ≠ 0 := fun h => hne (Subtype.ext h)
  have av : A.val v.val = c • v.val := Module.End.mem_eigenspace_iff.mp v.property
  have bv : B.val v.val = d • v.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have pw (u : H) (z : ℂ) (h : u.val v.val = z • v.val) (i : ℕ) :
      (u^i : H).val v.val = z^i • v.val := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ]
      change u.val ((u^i : H).val v.val) = _
      rw [ih,map_smul,h,mul_smul]
  have prim : IsPrimitiveRoot c p := by
    apply IsPrimitiveRoot.mk_of_lt c hp.pos
    · apply smul_left_injective ℂ hv0
      dsimp only
      rw [← pw A c av, show A ^ p = 1 by
        simp [A, ← map_pow, ← ha, pow_orderOf_eq_one], one_smul] <;> rfl
    intro i hi hip he
    have h := free (A^i) _ hv0 (by rw [pw A c av, he, one_smul])
    have h' : a^i = 1 := by simpa [A] using congrArg (fun u => (e u).1) h
    exact Nat.not_dvd_of_pos_of_lt hi hip (ha ▸ orderOf_dvd_iff_pow_eq_one.mpr h')
  have dp : d^p = 1 := by
    apply smul_left_injective ℂ hv0
    dsimp only
    rw [← pw B d bv, show B ^ p = 1 by
      simp [B, ← map_pow, ← hb, pow_orderOf_eq_one], one_smul] <;> rfl
  obtain ⟨i,_,hi⟩ := prim.eq_pow_of_pow_eq_one dp
  have h := free ((A^i)⁻¹ * B) _ hv0 (by
    change (A^i : H).val.symm (B.val v.val) = _
    rw [bv, ← hi, ← pw A c av, LinearIsometryEquiv.symm_apply_apply])
  have h' : b = 1 := by simpa [A,B] using congrArg (fun u => (e u).2) h
  exact False.elim (hp.ne_one (hb.symm.trans (orderOf_eq_one_iff.mpr h')))

open Path.Homotopic.Quotient
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {o : X}
structure Lift (o : X) where
  pt : X
  way : Path.Homotopic.Quotient o pt

def sheet (y : Lift o) (s : Set X) : Set (Lift o) :=
  {z | ∃ p : Path y.pt z.pt, range p ⊆ s ∧ y.way.trans (mk p) = z.way}

lemma center (y : Lift o) {s : Set X} (h : y.pt ∈ s) : y ∈ sheet y s :=
  ⟨Path.refl _, by simpa using h, by simp⟩

lemma dest {y z : Lift o} {s : Set X} (h : z ∈ sheet y s) : z.pt ∈ s := by
  obtain ⟨p,hp,_⟩ := h
  exact hp ⟨1,p.target⟩

lemma chain {y z w : Lift o} {s t : Set X} (h : z ∈ sheet y s)
    (k : w ∈ sheet z t) (l : t ⊆ s) : w ∈ sheet y s := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨p.trans q, by rw [Path.trans_range]; exact union_subset hp (hq.trans l),
    by rw [mk_trans, ← trans_assoc, ep, eq]⟩

lemma back {y z : Lift o} {s : Set X} (h : z ∈ sheet y s) : y ∈ sheet z s := by
  obtain ⟨p,hp,ep⟩ := h
  exact ⟨p.symm, by rwa [Path.symm_range], by rw [← ep,mk_symm,trans_assoc,trans_symm,trans_refl]⟩

instance : TopologicalSpace (Lift o) where
  IsOpen U := ∀ y ∈ U, ∃ s : Set X, IsOpen s ∧ y.pt ∈ s ∧ sheet y s ⊆ U
  isOpen_univ := fun y _ => ⟨univ,isOpen_univ,trivial,subset_univ _⟩
  isOpen_inter := by
    intro U W hu hw y hy
    obtain ⟨s,hs,hy₁,h₁⟩ := hu y hy.1
    obtain ⟨t,ht,hy₂,h₂⟩ := hw y hy.2
    exact ⟨s ∩ t,hs.inter ht,⟨hy₁,hy₂⟩,fun z hz =>
      ⟨h₁ (chain (center y hy₁) hz inter_subset_left), h₂ (chain (center y hy₂) hz inter_subset_right)⟩⟩
  isOpen_sUnion := by
    intro W hw y hy
    obtain ⟨U,hU,hy⟩ := mem_sUnion.mp hy
    obtain ⟨s,hs,hys,hsu⟩ := hw U hU y hy
    exact ⟨s,hs,hys,hsu.trans (subset_sUnion_of_mem hU)⟩

lemma sheet_open (y : Lift o) {s : Set X} (h : IsOpen s) : IsOpen (sheet y s) :=
  fun _ hz => ⟨s,h,dest hz,fun _ hw => chain hz hw Subset.rfl⟩

lemma proj_cont : Continuous (@Lift.pt X _ o) :=
  continuous_def.mpr fun s hs _ hy => ⟨s,hs,hy,fun _ hz => dest hz⟩

lemma sheet_inj (y : Lift o) {s : Set X} (h : IsSimplyConnected s) :
    InjOn Lift.pt (sheet y s) := by
  rintro ⟨x,a⟩ ⟨p,hp,ep⟩ ⟨z,b⟩ ⟨q,hq,eq⟩ rfl'
  change x = z at rfl'
  subst z
  have hx : x ∈ s := hp ⟨1,p.target⟩
  have hy : y.pt ∈ s := hp ⟨0,p.source⟩
  let sub (r : Path y.pt x) (hr : range r ⊆ s) : Path (⟨y.pt,hy⟩ : s) ⟨x,hx⟩ :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self t)⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source,Subtype.ext r.target⟩
  haveI := (simply_connected_iff_paths_homotopic.mp h).2 (⟨y.pt,hy⟩ : s) ⟨x,hx⟩
  have he : mk p = mk q := Path.Homotopic.Quotient.eq.mpr
    ((Path.Homotopic.Quotient.eq.mp (Subsingleton.elim (mk (sub p hp)) (mk (sub q hq)))).map
      ⟨Subtype.val,continuous_subtype_val⟩)
  change y.way.trans (mk p) = a at ep
  change y.way.trans (mk q) = b at eq
  rw [← ep, ← eq, he]

lemma small [ChartedSpace V X] (x : X) {U : Set X} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ s ⊆ U ∧ IsSimplyConnected s := by
  let e := (chartAt V x).restrOpen U hu
  have he : x ∈ e.source := ⟨mem_chart_source V x,hx⟩
  let f := e.toHomeomorphSourceTarget
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source he)
  let t := Metric.ball (e x) r
  let w := (Subtype.val : e.target → V) ⁻¹' t
  have hw : IsSimplyConnected w := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
    have eq : Subtype.val '' w = t := image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hs)
    rw [eq]
    haveI : ContractibleSpace t := (convex_ball (e x) r).contractibleSpace
      ⟨_,Metric.mem_ball_self hr⟩
    exact inferInstanceAs (SimplyConnectedSpace t)
  refine ⟨Subtype.val '' (f ⁻¹' w),e.open_source.isOpenMap_subtype_val _
    ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage f.continuous),
    ⟨⟨x,he⟩,Metric.mem_ball_self hr,rfl⟩,?_,IsEmbedding.subtypeVal.isSimplyConnected_image.mpr
      (f.isSimplyConnected_preimage.mpr hw)⟩
  rintro _ ⟨z,_,rfl⟩
  exact z.property.2

lemma proj_open [ChartedSpace V X] : IsOpenMap (@Lift.pt X _ o) := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨s,hs,hys,hsub⟩ := hu y hy
  obtain ⟨t,ht,hyt,hts,hc⟩ := small _ hs hys
  apply mem_of_superset (ht.mem_nhds hyt)
  intro x hx
  obtain ⟨p,hp⟩ := hc.isPathConnected.joinedIn _ hyt _ hx
  exact ⟨⟨x,y.way.trans (mk p)⟩,hsub ⟨p,range_subset_iff.mpr fun i => hts (hp i),rfl⟩,rfl⟩

abbrev Deck (o : X) := (FundamentalGroup X o)ᵐᵒᵖ

instance : MulAction (Deck o) (Lift o) where
  smul g y := ⟨y.pt,g.unop.trans y.way⟩
  one_smul y := by
    change Lift.mk y.pt ((Path.Homotopic.Quotient.refl o).trans y.way) = y
    rw [refl_trans]
  mul_smul g h y := by
    change Lift.mk y.pt ((g.unop.trans h.unop).trans y.way) =
      Lift.mk y.pt (g.unop.trans (h.unop.trans y.way))
    rw [trans_assoc]

lemma fiber {y z : Lift o} : y.pt = z.pt ↔ y ∈ MulAction.orbit (Deck o) z := by
  constructor
  · rcases y with ⟨x,a⟩
    rcases z with ⟨w,b⟩
    intro h
    change x = w at h
    subst w
    refine ⟨MulOpposite.op (a.trans b.symm),?_⟩
    change Lift.mk x ((a.trans b.symm).trans b) = _
    rw [trans_assoc,symm_trans,trans_refl]
  · rintro ⟨g,rfl⟩
    rfl

lemma cover [ChartedSpace V X] [PathConnectedSpace X] :
    IsQuotientCoveringMap (@Lift.pt X _ o) (Deck o) where
  toIsQuotientMap := proj_open.isQuotientMap proj_cont fun x =>
    ⟨⟨x,mk (PathConnectedSpace.somePath o x)⟩,rfl⟩
  continuous_const_smul g := by
    apply continuous_def.mpr
    intro U hu y hy
    obtain ⟨s,hs,hy',hsub⟩ := hu (g • y) hy
    refine ⟨s,hs,hy',?_⟩
    rintro z ⟨p,hp,ep⟩
    exact hsub ⟨p,hp,show (g.unop.trans y.way).trans (mk p) = g.unop.trans z.way by
      rw [trans_assoc,ep]⟩
  apply_eq_iff_mem_orbit := fiber
  disjoint y := by
    obtain ⟨s,hs,hy,_,hc⟩ := small y.pt isOpen_univ trivial
    refine ⟨sheet y s,(sheet_open y hs).mem_nhds (center y hy),?_⟩
    rintro g ⟨_,⟨⟨x,a⟩,hz,rfl⟩,hw⟩
    have hh := sheet_inj y hc hw hz rfl
    have he : g.unop.trans a = a := by
      change Lift.mk x (g.unop.trans a) = Lift.mk x a at hh
      exact eq_of_heq (Lift.mk.inj hh).2
    apply MulOpposite.unop_injective
    change g.unop = Path.Homotopic.Quotient.refl o
    rw [← trans_refl g.unop, ← trans_symm a, ← trans_assoc, he, trans_symm]

lemma follow {x z : X} (a : Path.Homotopic.Quotient o x) (p : Path x z) :
    ∃ f : C(I, Lift o), Lift.pt ∘ f = p ∧ f 0 = ⟨x,a⟩ ∧ f 1 = ⟨z,a.trans (mk p)⟩ := by
  let b := a.cast rfl p.source
  let f : I → Lift o := fun t => ⟨p t,b.trans (mk (p.subpath 0 t))⟩
  have hc : Continuous f := by
    apply continuous_def.mpr
    intro U hu
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨s,hs,hys,hsub⟩ := hu (f t) ht
    refine mem_of_superset (ordConnectedComponent_mem_nhds.mpr
      (p.continuous.continuousAt (hs.mem_nhds (show p t ∈ s from hys)))) ?_
    intro u hu
    apply hsub
    refine ⟨p.subpath t u, ?_, ?_⟩
    · rw [Path.range_subpath]
      exact image_subset_iff.mpr (mem_ordConnectedComponent.mp hu)
    change (b.trans (mk (p.subpath 0 t))).trans (mk (p.subpath t u)) = b.trans (mk (p.subpath 0 u))
    rw [trans_assoc, ← mk_trans]
    exact congrArg (b.trans ·) (Path.Homotopic.Quotient.eq.mpr
      ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩)
  refine ⟨⟨f,hc⟩,rfl,?_,?_⟩
  · change Lift.mk (p 0) (b.trans (mk (p.subpath 0 0))) = _
    rw [Path.subpath_self,mk_refl,trans_refl]
    exact (show ∀ (w : X) (h : w = x), Lift.mk w (a.cast rfl h) = Lift.mk x a by
      rintro _ rfl; simp only [cast_rfl_rfl]) _ p.source
  · change Lift.mk (p 1) (b.trans (mk (p.subpath 0 1))) = _
    rw [Path.subpath_zero_one,mk_cast]
    exact (show ∀ (u v : X) (h : u = x) (k : v = z),
      Lift.mk v ((a.cast rfl h).trans ((mk p).cast h k)) = Lift.mk z (a.trans (mk p)) by
      rintro _ _ rfl rfl; simp only [cast_rfl_rfl]) _ _ p.source p.target

lemma simply (hc : IsCoveringMap (@Lift.pt X _ o)) : SimplyConnectedSpace (Lift o) := by
  let root : Lift o := ⟨o,.refl _⟩
  have h (y : Lift o) : Joined root y := by
    rcases y with ⟨x,a⟩
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      obtain ⟨f,_,h₀,h₁⟩ := follow (Path.Homotopic.Quotient.refl o) p
      rw [refl_trans] at h₁
      exact ⟨⟨f,h₀,h₁⟩⟩
  refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨root⟩,fun x y => (h x).symm.trans (h y)⟩,?_⟩
  rintro ⟨x,a⟩ ⟨z,b⟩
  let P : C(Lift o,X) := ⟨Lift.pt,hc.continuous⟩
  have aux (q : Path.Homotopic.Quotient (Lift.mk x a) (Lift.mk z b)) : a.trans (q.map P) = b := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p =>
      obtain ⟨f,hf,h₀,h₁⟩ := follow a (p.map P.continuous)
      have eq := hc.eq_of_comp_eq f.continuous p.continuous hf 0 (h₀.trans p.source.symm)
      rw [← mk_map]
      exact eq_of_heq (Lift.mk.inj (h₁.symm.trans ((congrFun eq 1).trans p.target))).2
  constructor
  intro u v
  apply hc.injective_path_homotopic_map
  have he := congrArg (a.symm.trans ·) ((aux u).trans (aux v).symm)
  rw [← trans_assoc, ← trans_assoc,symm_trans,refl_trans,refl_trans] at he
  exact he

section General
variable {Y G : Type} [TopologicalSpace Y] [Group G] [MulAction G Y] {p : Y → X}
variable [T2Space X]

lemma haus (hp : IsCoveringMap p) : T2Space Y := by
  constructor
  intro y z h
  by_cases e : p y = p z
  · exact hp.isSeparatedMap y z e h
  obtain ⟨U,W,hU,hW,hy,hz,hdis⟩ := t2_separation e
  exact ⟨_,_,hU.preimage hp.continuous,hW.preimage hp.continuous,hy,hz,hdis.preimage p⟩

lemma proper [TopologicalSpace G] [DiscreteTopology G] (hp : IsQuotientCoveringMap p G) :
    ProperSMul G Y := by
  haveI : ContinuousConstSMul G Y := hp.toContinuousConstSMul
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
    ⟨⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩,?_⟩
  intro u y z h
  rw [nhds_prod_eq] at h
  have h₁ := h.fst
  have h₂ := h.snd
  have he : p y = p z := tendsto_nhds_unique
    ((hp.continuous.tendsto y).comp h₁) (((hp.continuous.tendsto z).comp h₂).congr'
      (Eventually.of_forall fun a : G × Y => (hp.map_smul a.1 (e := a.2)).symm))
  obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp he
  refine ⟨g,hg,?_⟩
  obtain ⟨W,hw,hd⟩ := hp.disjoint z
  have hg' : g⁻¹ • y = z := by rw [← hg,inv_smul_smul]
  have hw' : (fun a : G × Y => g⁻¹ • (a.1 • a.2)) ⁻¹' W ∈ (u : Filter (G × Y)) :=
    ((continuous_const_smul g⁻¹).tendsto y |>.comp h₁) (by rwa [hg'])
  apply (tendsto_const_nhds (x := g)).congr'
  have hw₂ : (fun a : G × Y => a.2) ⁻¹' W ∈ (u : Filter (G × Y)) := h₂ hw
  filter_upwards [hw',hw₂] with a ha hb
  exact (inv_mul_eq_one.mp (hd (g⁻¹ * a.1)
    ⟨_,⟨a.2,hb,mul_smul _ _ _⟩,ha⟩))

lemma count_cover [ConnectedSpace Y] {ι : Type} (U : ι → Set Y)
    (op : ∀ i, IsOpen (U i)) (all : ∀ y, ∃ i, y ∈ U i)
    (ct : ∀ y, {i | y ∈ U i}.Countable)
    [sc : ∀ i, SecondCountableTopology (U i)] : SecondCountableTopology Y := by
  classical
  let step (s : Set ι) := ⋃ i ∈ s, {j | (U i ∩ U j).Nonempty}
  have next (s : Set ι) (hs : s.Countable) : (step s).Countable := by
    apply hs.biUnion
    intro i _
    obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (U i)
    apply (hD.biUnion fun y _ => ct y.val).mono
    rintro j ⟨y,hi,hj⟩
    obtain ⟨x,hx,hx'⟩ := hd.exists_mem_open ((op j).preimage continuous_subtype_val)
      ⟨⟨y,hi⟩,hj⟩
    exact mem_biUnion hx hx'
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨i,hi⟩ := all y
  let A : ℕ → Set ι := Nat.rec {i} (fun _ s => step s)
  let R := ⋃ n, A n
  have cr : R.Countable := by
    apply countable_iUnion
    intro n
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact next _ ih
  haveI := cr.to_subtype
  let W := ⋃ j : R, U j
  have hw : IsClopen W := by
    refine ⟨isOpen_compl_iff.mp ?_,isOpen_iUnion (fun j : R => op j)⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨j,hj⟩ := all x
    apply mem_of_superset ((op j).mem_nhds hj)
    intro z hz h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨n,hn⟩ := mem_iUnion.mp k.property
    have hr : j ∈ R := mem_iUnion.mpr ⟨n+1,show j ∈ step (A n) from
      mem_biUnion hn (show (U k ∩ U j).Nonempty from ⟨z,hk,hz⟩)⟩
    exact hx (mem_iUnion.mpr ⟨⟨j,hr⟩,hj⟩)
  have hr : i ∈ R := mem_iUnion.mpr ⟨0,show i ∈ ({i} : Set ι) from rfl⟩
  haveI : ∀ j : R, SecondCountableTopology (U j) := fun j => sc _
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun j : R => op j)
    (hw.eq_univ ⟨y,mem_iUnion.mpr ⟨⟨i,hr⟩,hi⟩⟩)

lemma count_lift [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    (hp : IsQuotientCoveringMap p G) : SecondCountableTopology Y := by
  classical
  haveI : ContinuousConstSMul G Y := hp.toContinuousConstSMul
  have loc := (hp.isCoveringMap p G).isLocalHomeomorph
  choose e he heq using loc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => p '' (e y).source)
    (fun y => (hp.isCoveringMap p G).isLocalHomeomorph.isOpenMap _ (e y).open_source) (by
      intro x _
      obtain ⟨y,rfl⟩ := hp.surjective x
      exact mem_iUnion.mpr ⟨y,y,he y,rfl⟩)
  let a := fun i : ↥s × G => (Homeomorph.smul i.2 : Y ≃ₜ Y).toOpenPartialHomeomorph.trans (e i.1)
  haveI : ∀ i, SecondCountableTopology (a i).source := fun i => (a i).secondCountableTopology_source
  apply count_cover (fun i => (a i).source) (fun i => (a i).open_source)
  · intro y
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (mem_univ (p y)))
    obtain ⟨h, w, hw, hw'⟩ := mem_iUnion.mp hz
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp hw'
    exact ⟨(⟨z,h⟩,g),trivial,show g • y ∈ (e z).source by rwa [show g • y = w from hg]⟩
  intro y
  apply Set.Finite.countable
  apply Set.Finite.of_finite_image (f := @Prod.fst ↥s G) (Set.toFinite _)
  rintro ⟨i,g⟩ ⟨_,hg⟩ ⟨j,h⟩ ⟨_,hh⟩ hij
  change i = j at hij
  subst j
  change g • y ∈ (e i.val).source at hg
  change h • y ∈ (e i.val).source at hh
  have eq : g • y = h • y := (e i).injOn hg hh (by
    rw [← heq i,hp.map_smul,hp.map_smul])
  obtain ⟨W,hw,hd⟩ := hp.disjoint y
  have hy := mem_of_mem_nhds hw
  have gh := inv_mul_eq_one.mp (hd (g⁻¹ * h) ⟨y,⟨y,hy,by dsimp only; rw [mul_smul,← eq, inv_smul_smul]⟩,hy⟩)
  subst h
  rfl
end General

variable {M B : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B]
  {q : M → B} {x : M} {e : OpenPartialHomeomorph M E} {H : Subgroup U₂}

lemma LeafEq (he : LeafChart q x e H) {u v : E} (hu : u ∈ e.target) (hv : v ∈ e.target) :
    q (e.symm u) = q (e.symm v) ↔ ∃ g : H, g.val u.2 = v.2 := by
  rw [he.2.2.2.2 _ (e.map_target hu) _ (e.map_target hv),e.right_inv hu,e.right_inv hv]

lemma regularEq (he : LeafChart q x e ⊥) {a b : M} (ha : a ∈ e.source) (hb : b ∈ e.source) :
    q a = q b ↔ (e a).2 = (e b).2 := by
  rw [he.2.2.2.2 _ ha _ hb]
  constructor
  · rintro ⟨g,hg⟩
    rwa [show g.val = 1 from g.property] at hg
  · exact fun h => ⟨1, h⟩

lemma localInject (he : LeafChart q x e H) [Finite H] {y : M}
    (hy : y ∈ e.source) {d : OpenPartialHomeomorph M E} (hd : LeafChart q y d ⊥) :
    ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U, q a = q b → (e a).2 = (e b).2 := by
  have hd0 : (0 : E) ∈ d.target := hd.2.2.1 ▸ d.map_source hd.2.1
  have hi : d.symm 0 = y := by rw [← hd.2.2.1, d.left_inv hd.2.1]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (d.open_target.mem_nhds hd0)
      ((d.symm.continuousAt hd0) (e.open_source.mem_nhds (show d.symm 0 ∈ e.source by rw [hi]; exact hy))))
  refine ⟨d.source ∩ d ⁻¹' Metric.ball 0 r, inter_mem (d.open_source.mem_nhds hd.2.1)
    (d.continuousAt hd.2.1 (Metric.isOpen_ball.mem_nhds ?_)), ?_⟩
  · rw [hd.2.2.1]
    exact Metric.mem_ball_self hr
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hq
  have hab := (regularEq hd ha hb).mp hq
  let S := Metric.ball (0 : E) r ∩ {u | u.2 = (d a).2}
  have hc : Convex ℝ S := by
    apply (convex_ball (0 : E) r).inter
    intro u hu v hv s t _ _ hst
    change s • u.2 + t • v.2 = (d a).2
    rw [show u.2 = _ from hu, show v.2 = _ from hv, ← add_smul, hst, one_smul]
  let f := fun u : E => (e (d.symm u)).2
  have hf : ContinuousOn f S := (e.continuousOn.comp
    (d.symm.continuousOn.mono (fun _ hu => (hsub hu.1).1))
    (fun _ hu => (hsub hu.1).2)).snd
  have hfin : (f '' S).Finite := by
    apply (Set.finite_range (fun g : H => g.val (e a).2)).subset
    rintro _ ⟨u, hu, rfl⟩
    have hau : a ∈ e.source := by simpa [d.left_inv ha] using
      (show d.symm (d a) ∈ e.source from (hsub ha').2)
    apply (he.2.2.2.2 a hau _ (hsub hu.1).2).mp
    apply (regularEq hd ha (d.map_target (hsub hu.1).1)).mpr
    rw [d.right_inv (hsub hu.1).1]
    exact hu.2.symm
  have hs := (hc.isPreconnected.image f hf).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  have heq := hs (mem_image_of_mem f (show d a ∈ S from ⟨ha', rfl⟩))
    (mem_image_of_mem f (show d b ∈ S from ⟨hb', hab.symm⟩))
  simpa only [f, d.left_inv ha, d.left_inv hb] using heq

lemma near (e : OpenPartialHomeomorph M E) {u : E} (hu : u ∈ e.target)
    {U : Set M} (hU : U ∈ 𝓝 (e.symm u)) (v : V) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, (u.1, u.2 + t • v) ∈ e.target ∧
      e.symm (u.1, u.2 + t • v) ∈ U := by
  have hc : Tendsto (fun t : ℂ => (u.1, u.2 + t • v)) (𝓝[≠] 0) (𝓝 u) := by
    have hc : Continuous (fun t : ℂ => (u.1, u.2 + t • v)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  exact hc.eventually (inter_mem (e.open_target.mem_nhds hu) (e.symm.continuousAt hu hU))

lemma free_at (he : LeafChart q x e H) [Finite H] (g : H)
    {u : E} (hu : u ∈ e.target) (hg : g.val u.2 = u.2)
    {d : OpenPartialHomeomorph M E} (hd : LeafChart q (e.symm u) d ⊥) : g = 1 := by
  obtain ⟨U,hU,h⟩ := localInject he (e.map_target hu) hd
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro v
  obtain ⟨t, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ht⟩ := ((near e hu hU v).and
    ((near e hu hU (g.val v)).and self_mem_nhdsWithin)).exists
  have hh := h _ ha' _ hb' ((LeafEq he ha hb).mpr ⟨g, by simp only [map_add, hg, map_smul]⟩)
  rw [e.right_inv ha, e.right_inv hb] at hh
  exact (smul_right_injective V (show t ≠ 0 from ht) (add_left_cancel hh)).symm

lemma eliminate [T2Space B] (hq : Continuous q) (F : Set B) (hf : F.Finite)
    (reg : ∀ y, q y ∉ F → ∃ d, LeafChart q y d ⊥)
    (he : LeafChart q x e H) (hH : LocalGroup H) : H = ⊥ := by
  haveI := hH.1
  apply group_trivial H hH
  intro g v hv hg
  have hu : (0 : E) ∈ e.target := he.2.2.1 ▸ e.map_source he.2.1
  let U := q ⁻¹' (F \ {q (e.symm 0)})ᶜ
  have hU : U ∈ 𝓝 (e.symm 0) :=
    hq.continuousAt ((show (F \ {q (e.symm 0)}).Finite from hf.diff).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨t, ⟨ht, ht'⟩, hn⟩ := ((near e hu hU v).and self_mem_nhdsWithin).exists
  have hne : q (e.symm (0, 0 + t • v)) ≠ q (e.symm 0) := by
    intro heq
    obtain ⟨a, ha⟩ := (LeafEq he hu ht).mp heq.symm
    have : t • v = 0 := by simpa using ha.symm
    exact smul_ne_zero (show t ≠ 0 from hn) hv this
  obtain ⟨d,hd⟩ := reg _ (fun h => ht' ⟨h, hne⟩)
  exact free_at he g ht (by simp [hg]) hd

lemma transverse (hq : Continuous q) (ho : IsOpenMap q)
    (he : LeafChart q x e ⊥) : ∃ f : OpenPartialHomeomorph V B, 0 ∈ f.source ∧
    f 0 = q x ∧ ∀ v ∈ f.source, (0, v) ∈ e.target ∧ f v = q (e.symm (0, v)) := by
  classical
  let s := {v : V | ((0 : ℂ), v) ∈ e.target}
  let f := fun v : V => q (e.symm (0, v))
  have hs : IsOpen s := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hc : ContinuousOn f s := hq.comp_continuousOn (e.symm.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))
  have hi : InjOn f s := by
    intro u hu v hv h
    have hh := (regularEq he (e.map_target hu) (e.map_target hv)).mp h
    rwa [e.right_inv hu, e.right_inv hv] at hh
  have hop (t : Set V) (ht : IsOpen t) (hst : t ⊆ s) : IsOpen (f '' t) := by
    have eq : f '' t = q '' (e.source ∩ (fun a => (e a).2) ⁻¹' t) := by
      ext b
      constructor
      · rintro ⟨v,hv,rfl⟩
        have h : (0,v) ∈ e.target := hst hv
        refine ⟨_, ⟨e.map_target h, ?_⟩, rfl⟩
        change (e (e.symm (0,v))).2 ∈ t
        rwa [e.right_inv h]
      · rintro ⟨a, ⟨ha,hv⟩,rfl⟩
        have h : (0,(e a).2) ∈ e.target := hst hv
        refine ⟨_, hv, (regularEq he (e.map_target h) ha).mpr ?_⟩
        rw [e.right_inv h]
    rw [eq]
    exact ho _ (e.continuousOn.snd.isOpen_inter_preimage e.open_source ht)
  have hop' : IsOpenMap (s.domRestrict f) := by
    intro t ht
    rw [show s.domRestrict f '' t = f '' (Subtype.val '' t) from (image_image f Subtype.val t).symm]
    exact hop _ (hs.isOpenMap_subtype_val _ ht) (image_subset_iff.mpr fun x _ => x.property)
  let g := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f s) hc hop' hs
  have h0 : (0 : E) ∈ e.target := he.2.2.1 ▸ e.map_source he.2.1
  refine ⟨g, h0, ?_, fun _ h => ⟨h, rfl⟩⟩
  change q (e.symm 0) = q x
  rw [← he.2.2.1, e.left_inv he.2.1]

lemma fromCover (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (reg : ∀ x, ∃ e, LeafChart q x e ⊥)
    {Y G : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [SimplyConnectedSpace Y] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [MulAction G Y] [ProperSMul G Y] {p : Y → B} (hp : IsQuotientCoveringMap p G) : Good q := by
  have loc : IsLocalHomeomorph p := (hp.isCoveringMap p G).isLocalHomeomorph
  have atlas : ∀ y : Y, ∃ a : OpenPartialHomeomorph Y V, y ∈ a.source := by
    intro y
    obtain ⟨x,hx⟩ := hs (p y)
    obtain ⟨e,he⟩ := reg x
    obtain ⟨f,hf,h0,-⟩ := transverse hq ho he
    obtain ⟨a,ha,ha'⟩ := loc y
    refine ⟨a.trans f.symm, ha, ?_⟩
    change a y ∈ f.target
    rw [← ha', ← hx, ← h0]
    exact f.map_source hf
  choose a ha using atlas
  letI : ChartedSpace V Y := ⟨univ, a, ha, fun _ => trivial⟩
  refine ⟨Y,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,p,?_,hp.toIsQuotientMap,?_,?_⟩
  · intro g U _ hU hg
    obtain ⟨y,hy⟩ := hU
    obtain ⟨W,hW,hg'⟩ := hp.disjoint y
    exact hg' g ⟨y, ⟨y, mem_of_mem_nhds hW, hg y hy⟩, mem_of_mem_nhds hW⟩
  · intro y z
    rw [eq_comm]
    exact hp.apply_eq_iff_mem_orbit
  intro x
  obtain ⟨e,he⟩ := reg x
  obtain ⟨f,hf,h0,hf'⟩ := transverse hq ho he
  obtain ⟨y,hy⟩ := hp.surjective (f 0)
  obtain ⟨d,hd,hd'⟩ := loc y
  refine ⟨e,⊥,he,f.trans d.symm, ⟨hf, ?_⟩, ?_⟩
  · change f 0 ∈ d.target
    rw [← hy, hd']
    exact d.map_source hd
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := hv
  refine ⟨(hf' v hv₁).1, ?_⟩
  change p (d.symm (f v)) = _
  have hvt : f v ∈ d.target := hv₂
  rw [hd', d.right_inv hvt, (hf' v hv₁).2]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_401325.main := by
  intro M _ _ _ _ _ _ B _ _ q hq ho hs _
  rintro ⟨F,hf,charts⟩
  have reg : ∀ y, q y ∉ F → ∃ d, LeafChart q y d ⊥ := by
    intro y hy
    obtain ⟨d,H,hd,_,h⟩ := charts y
    have hh : H = ⊥ := Classical.byContradiction fun hn => hy (h.mpr hn)
    exact ⟨d, hh ▸ hd⟩
  have allreg : ∀ x, ∃ e, LeafChart q x e ⊥ := by
    intro x
    obtain ⟨e,H,he,hH,_⟩ := charts x
    exact ⟨e, eliminate hq F hf reg he hH ▸ he⟩
  have atl : ∀ b : B, ∃ a : OpenPartialHomeomorph B V, b ∈ a.source := by
    intro b
    obtain ⟨x,rfl⟩ := hs b
    obtain ⟨e,he⟩ := allreg x
    obtain ⟨f,hf0,h0,-⟩ := transverse hq ho he
    exact ⟨f.symm, h0 ▸ f.map_source hf0⟩
  choose a ha using atl
  letI : ChartedSpace V B := ⟨univ, a, ha, fun _ => trivial⟩
  haveI : CompactSpace B := hs.compactSpace hq
  haveI : ConnectedSpace B := hs.connectedSpace hq
  haveI := ChartedSpace.locallyPathConnectedSpace V B
  haveI := ChartedSpace.secondCountable_of_sigmaCompact V B
  haveI : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  letI : TopologicalSpace (Deck b) := ⊥
  haveI : DiscreteTopology (Deck b) := ⟨rfl⟩
  have hp := cover (o := b)
  have hc := hp.isCoveringMap _ _
  haveI := haus hc
  haveI := simply hc
  haveI := count_lift hp
  haveI := proper hp
  exact fromCover hq ho hs allreg hp
