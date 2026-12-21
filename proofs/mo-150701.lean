import OMAStatements.S_mo_150701

/-!
Crux. For every natural number n, every four topological spaces X, B, E and D,
every continuous p : X → B, c : E → X, q : D → B and r : E → D, and every
e : E, suppose the following hold. The space E is path connected and D is
connected. For every b : D and every open neighborhood V of b, there is a
contractible open neighborhood U of b contained in V. For every a : B there
is a trivialization of p with fiber (ℝ/ℤ)ⁿ whose base set contains a. The
maps c and q are covering maps and q ∘ r = p ∘ c. The map π₁(r, e) is
bijective and the fiber inclusion at c e is injective on fundamental groups
with image exactly the kernel of π₁(p, c e). Then for every b : D there is
an open neighborhood U of b and a homeomorphism U × ℝⁿ → r⁻¹(U) such that
for every (y, v) ∈ U × ℝⁿ its image under r is y.
-/

open Set Filter Topology Bundle unitInterval

namespace OMA.TorusProof

noncomputable section

universe u v
variable {X : Type u} [TopologicalSpace X]

private abbrev PathClass (x y : X) := Path.Homotopic.Quotient x y

private lemma class_map_trans {Y : Type*} [TopologicalSpace Y]
    {x y z : X} (p : PathClass x y) (q : PathClass y z) (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

private lemma class_cancel_right {x y z : X} (p q : PathClass x y) (r : PathClass y z)
    (h : p.trans r = q.trans r) : p = q := by
  simpa [Path.Homotopic.Quotient.trans_assoc] using
    congrArg (fun s => s.trans r.symm) h

private structure CoverChart (X : Type u) [TopologicalSpace X] where
  carrier : Set X
  isOpen_carrier : IsOpen carrier
  contractible : ContractibleSpace carrier
  center : carrier

private lemma CoverChart.simplyConnected (W : CoverChart X) : SimplyConnectedSpace W.carrier := by
  letI := W.contractible
  infer_instance

private def CoverBasis (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ W : CoverChart X, x ∈ W.carrier ∧ W.carrier ⊆ U

private def CoverChart.inclusion (W : CoverChart X) : C(W.carrier, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def CoverChart.path (W : CoverChart X) (a b : W.carrier) :
    PathClass (a : X) (b : X) := by
  letI := W.simplyConnected
  exact (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)).map W.inclusion

private lemma CoverChart.path_trans (W : CoverChart X) (a b c : W.carrier) :
    (W.path a b).trans (W.path b c) = W.path a c := by
  letI := W.simplyConnected
  let p : PathClass a b := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
  let q : PathClass b c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b c)
  let r : PathClass a c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a c)
  change (p.map W.inclusion).trans (q.map W.inclusion) = r.map W.inclusion
  exact (class_map_trans p q W.inclusion).symm.trans
    (congrArg (fun s : PathClass a c => s.map W.inclusion) (Subsingleton.elim _ _))

private lemma CoverChart.path_mono (W V : CoverChart X) (h : W.carrier ⊆ V.carrier)
    (a b : W.carrier) : W.path a b = V.path ⟨a, h a.2⟩ ⟨b, h b.2⟩ := by
  letI := W.simplyConnected
  letI := V.simplyConnected
  let j : C(W.carrier, V.carrier) :=
    ⟨fun z => ⟨z, h z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let p : PathClass a b := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
  let q : PathClass (j a) (j b) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (j a) (j b))
  change p.map (V.inclusion.comp j) = q.map V.inclusion
  exact (Path.Homotopic.Quotient.map_comp (p := p)).trans
    (congrArg (fun r : PathClass (j a) (j b) => r.map V.inclusion) (Subsingleton.elim _ _))

private def CoverChart.link [PathConnectedSpace X] (W : CoverChart X) (x : X) :
    PathClass (W.center : X) x :=
  by
    classical
    exact if h : x ∈ W.carrier then W.path W.center ⟨x, h⟩
      else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

private lemma CoverChart.link_eq [PathConnectedSpace X] (W : CoverChart X)
    (x : W.carrier) : W.link x = W.path W.center x :=
  by classical exact dif_pos x.2

private lemma CoverChart.link_trans [PathConnectedSpace X] (W : CoverChart X)
    (x y : W.carrier) : (W.link x).trans (W.path x y) = W.link y := by
  rw [W.link_eq x, W.link_eq y, W.path_trans]

private lemma transition_constant [PathConnectedSpace X] (W V R : CoverChart X)
    (hW : R.carrier ⊆ W.carrier) (hV : R.carrier ⊆ V.carrier) (x y : R.carrier) :
    (W.link y).trans (V.link y).symm = (W.link x).trans (V.link x).symm := by
  have hw := W.link_trans ⟨x, hW x.2⟩ ⟨y, hW y.2⟩
  have hv := V.link_trans ⟨x, hV x.2⟩ ⟨y, hV y.2⟩
  change (W.link x).trans (W.path ⟨x, hW x.2⟩ ⟨y, hW y.2⟩) = W.link y at hw
  change (V.link x).trans (V.path ⟨x, hV x.2⟩ ⟨y, hV y.2⟩) = V.link y at hv
  rw [← R.path_mono W hW x y] at hw
  rw [← R.path_mono V hV x y] at hv
  apply class_cancel_right _ _ (V.link y)
  calc
    ((W.link y).trans (V.link y).symm).trans (V.link y) = W.link y := by simp
    _ = (W.link x).trans (R.path x y) := hw.symm
    _ = ((W.link x).trans (V.link x).symm).trans (V.link y) := by
      rw [← hv, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (V.link x).symm (V.link x)]
      simp

variable [PathConnectedSpace X]
variable {F : Type v} [TopologicalSpace F] [DiscreteTopology F]

private structure PathTransport (X : Type u) [TopologicalSpace X] (F : Type v) where
  run : ∀ {x y : X}, PathClass x y → F → F
  refl : ∀ x a, run (Path.Homotopic.Quotient.refl x) a = a
  trans : ∀ {x y z : X} (p : PathClass x y) (q : PathClass y z) (a : F),
    run (p.trans q) a = run q (run p a)

private def transportCore (basis : CoverBasis X) (T : PathTransport X F) :
    FiberBundleCore (CoverChart X) X F := by
  classical
  let charts := fun x : X => basis x univ isOpen_univ (mem_univ x)
  refine {
    baseSet := CoverChart.carrier
    isOpen_baseSet := CoverChart.isOpen_carrier
    indexAt := fun x => (charts x).choose
    mem_baseSet_at := fun x => (charts x).choose_spec.1
    coordChange := fun i j x => T.run ((i.link x).trans (j.link x).symm)
    coordChange_self := ?_
    continuousOn_coordChange := ?_
    coordChange_comp := ?_ }
  · intro i x hx a
    rw [Path.Homotopic.Quotient.trans_symm, T.refl]
  · intro i j
    rw [continuousOn_iff_continuous_restrict]
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    rintro ⟨⟨x,a⟩, hx⟩
    obtain ⟨R, hxR, hR⟩ := basis x _ (i.isOpen_carrier.inter j.isOpen_carrier) hx.1
    refine ⟨Subtype.val ⁻¹' (R.carrier ×ˢ {a}), ?_, ⟨hxR, rfl⟩, ?_⟩
    · exact (R.isOpen_carrier.prod (isOpen_discrete _)).preimage continuous_subtype_val
    rintro ⟨⟨y,b⟩, hy⟩ ⟨hyR, hb⟩
    change b = a at hb
    subst b
    simp only [Set.restrict_apply]
    rw [transition_constant i j R (fun z hz => (hR hz).1) (fun z hz => (hR hz).2)
      ⟨x,hxR⟩ ⟨y,hyR⟩]
  · intro i j k x hx a
    rw [← T.trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (j.link x).symm (j.link x)]
    simp


private lemma CoverChart.path_eq_mk (W : CoverChart X) (x y : W.carrier)
    (γ : Path (x : X) (y : X)) (hγ : ∀ t, γ t ∈ W.carrier) :
    W.path x y = Path.Homotopic.Quotient.mk γ := by
  letI := W.simplyConnected
  let Γ : Path x y :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  have hmap : Γ.map W.inclusion.continuous = γ := by
    ext t
    rfl
  have hm : (Path.Homotopic.Quotient.mk Γ).map W.inclusion =
      Path.Homotopic.Quotient.mk γ :=
    congrArg (fun q : Path (x : X) (y : X) => Path.Homotopic.Quotient.mk q) hmap
  exact (congrArg (fun q : PathClass x y => q.map W.inclusion)
    (Subsingleton.elim _ _)).trans hm

private def corePoint (basis : CoverBasis X) (T : PathTransport X F) (x : X) (a : F) :
    (transportCore basis T).TotalSpace :=
  let Z := transportCore basis T
  ⟨x, T.run ((Z.indexAt x).link x).symm a⟩

private lemma corePoint_injective (basis : CoverBasis X) (T : PathTransport X F) (x : X) :
    Function.Injective (corePoint basis T x) := by
  intro a b h
  let Z := transportCore basis T
  let p := (Z.indexAt x).link x
  have h' : T.run p.symm a = T.run p.symm b := congrArg (fun e : Z.TotalSpace => e.2) h
  simpa [← T.trans, T.refl] using congrArg (T.run p) h'

private lemma corePoint_chart (basis : CoverBasis X) (T : PathTransport X F)
    (i : CoverChart X) (x : X) (a : F) :
    corePoint basis T x a =
      ((transportCore basis T).localTriv i).toOpenPartialHomeomorph.symm
        (x, T.run (i.link x).symm a) := by
  let Z := transportCore basis T
  change (⟨x, T.run ((Z.indexAt x).link x).symm a⟩ : Z.TotalSpace) =
    ⟨x, T.run ((i.link x).trans ((Z.indexAt x).link x).symm) (T.run (i.link x).symm a)⟩
  simp [← T.trans, ← Path.Homotopic.Quotient.trans_assoc]

private lemma transportLift_continuous (basis : CoverBasis X) (T : PathTransport X F)
    {x y : X} (γ : Path x y) (a : F) :
    Continuous (fun t : I => corePoint basis T (γ t)
      (T.run (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) a)) := by
  let Z := transportCore basis T
  rw [continuous_iff_continuousAt]
  intro t
  let i := Z.indexAt (γ t)
  have ht : γ t ∈ i.carrier := Z.mem_baseSet_at _
  let k := T.run (i.link (γ t)).symm
    (T.run (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) a)
  have hc : ContinuousAt
      (fun s : I => (Z.localTriv i).toOpenPartialHomeomorph.symm (γ s, k)) t :=
    ((Z.localTriv i).continuousAt_symm_prodMk_left (v := k) ht).comp γ.continuous.continuousAt
  apply hc.congr
  have hn : γ ⁻¹' i.carrier ∈ 𝓝 t :=
    γ.continuous.continuousAt.preimage_mem_nhds (i.isOpen_carrier.mem_nhds ht)
  obtain ⟨b,c, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
  filter_upwards [hI] with s hs
  have hts : ∀ d, γ.subpath t s d ∈ i.carrier := by
    intro d
    have hd : γ.subpath t s d ∈ range (γ.subpath t s) := mem_range_self d
    rw [γ.range_subpath] at hd
    obtain ⟨v, hv, heq⟩ := hd
    rw [← heq]
    exact hsub (uIcc_subset_Icc htI hs hv)
  have hlink : (i.link (γ t)).trans (Path.Homotopic.Quotient.mk (γ.subpath t s)) =
      i.link (γ s) := by
    have h := i.link_trans ⟨γ t, ht⟩ ⟨γ s, hsub hs⟩
    rw [i.path_eq_mk _ _ _ hts] at h
    exact h
  have htrans :
      (Path.Homotopic.Quotient.mk (γ.subpath 0 t)).trans
          (Path.Homotopic.Quotient.mk (γ.subpath t s)) =
        Path.Homotopic.Quotient.mk (γ.subpath 0 s) :=
    Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath γ 0 t s⟩
  have hback (r : PathClass (i.center : X) (γ t)) (q : PathClass (γ t) (γ s)) :
      q.trans (r.trans q).symm = r.symm := by
    apply class_cancel_right _ _ (r.trans q)
    rw [Path.Homotopic.Quotient.trans_assoc q, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc r.symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [corePoint_chart basis T i]
  apply congrArg (fun b => (Z.localTriv i).toOpenPartialHomeomorph.symm (γ s, b))
  change k = T.run (i.link (γ s)).symm
    (T.run (Path.Homotopic.Quotient.mk (γ.subpath 0 s)) a)
  rw [← htrans, T.trans, ← T.trans, ← hlink, hback]

private lemma PathTransport.run_cast (T : PathTransport X F) {x y x' y' : X}
    (q : PathClass x y) (hx : x' = x) (hy : y' = y) (a : F) :
    T.run (q.cast hx hy) a = T.run q a := by
  cases hx
  cases hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma transportCore_cover (basis : CoverBasis X) (T : PathTransport X F) :
    IsCoveringMap (transportCore basis T).proj :=
  IsCoveringMap.mk _ (fun _ => F) (transportCore basis T).localTrivAt
    (transportCore basis T).mem_baseSet_at

private lemma transportCore_monodromy (basis : CoverBasis X) (T : PathTransport X F)
    {x y : X} (q : PathClass x y) (a : F) :
    (transportCore_cover basis T).monodromy q ⟨corePoint basis T x a, rfl⟩ =
      ⟨corePoint basis T y (T.run q a), rfl⟩ := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let Z := transportCore basis T
    let Γ : Path (corePoint basis T x a)
        (corePoint basis T y (T.run (Path.Homotopic.Quotient.mk γ) a)) :=
      ⟨⟨fun t => corePoint basis T (γ t)
          (T.run (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) a),
        transportLift_continuous basis T γ a⟩,
       by simp [T.refl],
       by
         change corePoint basis T (γ 1)
           (T.run (Path.Homotopic.Quotient.mk (γ.subpath 0 1)) a) = _
         rw [γ.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, T.run_cast, γ.target]⟩
    have hmap : Γ.map Z.continuous_proj = γ := by
      ext t
      rfl
    exact (transportCore_cover basis T).monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk Γ) <| by
        change Path.Homotopic.Quotient.mk (Γ.map Z.continuous_proj) =
          (Path.Homotopic.Quotient.mk γ).cast rfl rfl
        rw [Path.Homotopic.Quotient.cast_rfl_rfl, hmap]
        rfl


private def transportFiberEquiv (basis : CoverBasis X) (T : PathTransport X F) (x : X) :
    F ≃ (transportCore basis T).proj ⁻¹' {x} where
  toFun a := ⟨corePoint basis T x a, rfl⟩
  invFun e := T.run ((transportCore basis T).indexAt e.1.1 |>.link e.1.1) e.1.2
  left_inv a := by
    let l := (transportCore basis T).indexAt x |>.link x
    change T.run l (T.run l.symm a) = a
    rw [← T.trans, Path.Homotopic.Quotient.symm_trans, T.refl]
  right_inv := by
    rintro ⟨⟨y,b⟩,hy⟩
    change y = x at hy
    subst y
    apply Subtype.ext
    change corePoint basis T x (T.run _ b) = ⟨x,b⟩
    let l := (transportCore basis T).indexAt x |>.link x
    change (⟨x, T.run l.symm (T.run l b)⟩ : (transportCore basis T).TotalSpace) = ⟨x,b⟩
    change F at b
    congr 1
    rw [← T.trans, Path.Homotopic.Quotient.trans_symm, T.refl]

private def pathsFrom (x : X) (y : X) : PathClass x y := by
  classical
  exact if h : y = x then (Path.Homotopic.Quotient.refl x).cast rfl h
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)

private lemma pathsFrom_self (x : X) : pathsFrom x x = Path.Homotopic.Quotient.refl x := by
  classical
  simp [pathsFrom]

private def actionTransport (x : X) [MulAction (FundamentalGroup X x) F] :
    PathTransport X F where
  run {b c} q a := FundamentalGroup.fromPath
    ((pathsFrom x b).trans (q.trans (pathsFrom x c).symm)) • a
  refl b a := by
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
    exact one_smul _ _
  trans {b c d} p q a := by
    rw [← mul_smul, FundamentalGroup.mul_def]
    congr 1
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (pathsFrom x c).symm (pathsFrom x c)]
    simp

private lemma actionTransport_loop (x : X) [MulAction (FundamentalGroup X x) F]
    (g : FundamentalGroup X x) (a : F) :
    (actionTransport x).run g a = g • a := by
  change FundamentalGroup.fromPath
    ((pathsFrom x x).trans (g.toPath.trans (pathsFrom x x).symm)) • a = g • a
  rw [pathsFrom_self, Path.Homotopic.Quotient.refl_trans]
  change FundamentalGroup.fromPath (g.toPath.trans (Path.Homotopic.Quotient.refl x)) • a = _
  rw [Path.Homotopic.Quotient.trans_refl]

private lemma actionTransport_from (x y : X) [MulAction (FundamentalGroup X x) F]
    (a : F) : (actionTransport x).run (pathsFrom x y) a = a := by
  change FundamentalGroup.fromPath
      ((pathsFrom x x).trans ((pathsFrom x y).trans (pathsFrom x y).symm)) • a = a
  rw [pathsFrom_self, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  exact one_smul _ _

private lemma range_map_iff_monodromy {E : Type*} [TopologicalSpace E]
    (p : C(E, X)) (cov : IsCoveringMap p) (e : E) (g : FundamentalGroup X (p e)) :
    g ∈ (FundamentalGroup.map p e).range ↔ cov.monodromy g ⟨e,rfl⟩ = ⟨e,rfl⟩ := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact cov.monodromy_map γ
  · intro h
    let ε : p ⁻¹' {p e} := ⟨e,rfl⟩
    have he : e = (cov.monodromy g ε : E) := (congrArg Subtype.val h).symm
    refine ⟨(cov.liftPathQuotient g ε).cast rfl he, ?_⟩
    change ((cov.liftPathQuotient g ε).cast rfl he).map p = g
    rw [Path.Homotopic.Quotient.map_cast]
    have hp : (cov.liftPathQuotient g ε).map p = g.toPath.cast ε.2 (cov.monodromy g ε).2 :=
      cov.map_liftPathQuotient g ε
    rw [hp]
    change (g.toPath.cast _ _).cast _ _ = g.toPath
    exact (g.toPath.cast_cast _ _ _ _).trans (g.toPath.cast_rfl_rfl)

private lemma coverBasis_charted {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H X] : CoverBasis X := by
  intro x U hU hx
  let e := chartAt H x
  have hxe : x ∈ e.source := mem_chart_source H x
  have het : e x ∈ e.target := e.map_source hxe
  have hUn : U ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hxe]
    exact hU.mem_nhds hx
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds het)
      ((e.continuousAt_symm het).preimage_mem_nhds hUn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let W := e.symm '' Metric.ball (e x) r
  have hsub : Metric.ball (e x) r ⊆ e.symm.source := fun z hz => (hball hz).1
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
  have hxW : x ∈ W := ⟨e x, Metric.mem_ball_self hr, e.left_inv hxe⟩
  let h : Metric.ball (e x) r ≃ₜ W := e.symm.homeomorphOfImageSubsetSource hsub rfl
  letI : ContractibleSpace (Metric.ball (e x) r) := Metric.contractibleSpace_ball hr
  exact ⟨⟨W,hW,h.symm.contractibleSpace,⟨x,hxW⟩⟩, hxW, fun _ ⟨z,hz,hzx⟩ => hzx ▸ (hball hz).2⟩

omit [PathConnectedSpace X] in
private lemma fgMapOfEq_rfl {Y : Type*} [TopologicalSpace Y] (f : C(X,Y)) (x : X) :
    FundamentalGroup.mapOfEq f (x := x) (y := f x) rfl = FundamentalGroup.map f x := by
  ext g
  rw [FundamentalGroup.mapOfEq_apply]
  exact (g.toPath.map f).cast_rfl_rfl


private def fgCongr {x y : X} (h : x = y) :
    FundamentalGroup X x ≃* FundamentalGroup X y := by
  subst y
  exact MulEquiv.refl _

private structure SubgroupCover (x : X) (H : Subgroup (FundamentalGroup X x)) where
  Total : Type u
  topology : TopologicalSpace Total
  proj : C(Total, X)
  isCover : IsCoveringMap proj
  point : proj ⁻¹' {x}
  pathConnected : PathConnectedSpace Total
  fibers (y : X) : (FundamentalGroup X x ⧸ H) ≃ proj ⁻¹' {y}
  map_range : (FundamentalGroup.mapOfEq proj point.2).range = H

private def subgroupCover (basis : CoverBasis X) (x : X)
    (H : Subgroup (FundamentalGroup X x)) : SubgroupCover x H := by
  let F := FundamentalGroup X x ⧸ H
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  let T : PathTransport X F := actionTransport x
  let Z := transportCore basis T
  let q : C(Z.TotalSpace, X) := ⟨Z.proj, Z.continuous_proj⟩
  let cov : IsCoveringMap q := transportCore_cover basis T
  let c : F := QuotientGroup.mk 1
  let e₀ : q ⁻¹' {x} := ⟨corePoint basis T x c,rfl⟩
  have conn (z : Z.TotalSpace) : Joined e₀.1 z := by
    obtain ⟨a, ha⟩ := (transportFiberEquiv basis T (q z)).surjective ⟨z, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    have hga : g • c = (g : F) := by
      change g • (QuotientGroup.mk 1 : FundamentalGroup X x ⧸ H) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    let γ := g.toPath.trans (pathsFrom x (q z))
    have hT : T.run γ c = (g : F) := by
      dsimp only [γ]
      rw [T.trans, show T.run g.toPath c = g • c from actionTransport_loop x g c]
      exact (actionTransport_from x (q z) _).trans hga
    have hm : cov.monodromy γ e₀ = ⟨z, rfl⟩ := by
      rw [show cov.monodromy γ e₀ = ⟨corePoint basis T (q z) (T.run γ c),rfl⟩
        from transportCore_monodromy basis T γ c, hT]
      exact ha
    obtain ⟨Γ⟩ := cov.liftPathQuotient γ e₀
    exact ⟨Γ.cast rfl ((congrArg Subtype.val hm).symm)⟩
  refine ⟨Z.TotalSpace, inferInstance, q, cov, e₀,
    ⟨⟨e₀.1⟩, fun y z => (conn y).symm.trans (conn z)⟩,
    transportFiberEquiv basis T, ?_⟩
  change (FundamentalGroup.mapOfEq q (show q e₀.1 = x from rfl)).range = H
  rw [show FundamentalGroup.mapOfEq q (show q e₀.1 = x from rfl) =
    (FundamentalGroup.map q e₀.1 : _ →* FundamentalGroup X x) from fgMapOfEq_rfl q e₀.1]
  ext g
  refine (range_map_iff_monodromy q cov e₀.1 g).trans ?_
  change cov.monodromy g e₀ = e₀ ↔ _
  rw [show cov.monodromy g e₀ = ⟨corePoint basis T x (T.run g c),rfl⟩
      from transportCore_monodromy basis T g c]
  change transportFiberEquiv basis T x (T.run g c) = transportFiberEquiv basis T x c ↔ _
  rw [Equiv.apply_eq_iff_eq, show T.run g c = g • c from actionTransport_loop x g c]
  change g • (QuotientGroup.mk 1 : FundamentalGroup X x ⧸ H) = QuotientGroup.mk 1 ↔ _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
  change (1 : FundamentalGroup X x)⁻¹ * g ∈ H ↔ g ∈ H
  rw [inv_one, one_mul]


omit [PathConnectedSpace X] in
private lemma fgMapOfEq_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  subst y
  subst z
  rw [fgMapOfEq_rfl, fgMapOfEq_rfl, fgMapOfEq_rfl]
  ext a
  exact Path.Homotopic.Quotient.map_comp (p := a.toPath)

omit [PathConnectedSpace X] in
private lemma fgMapOfEq_id {f : C(X,X)} (h : f = ContinuousMap.id X) (x : X)
    (hx : f x = x) : FundamentalGroup.mapOfEq f hx = MonoidHom.id _ := by
  subst f
  change FundamentalGroup.mapOfEq (ContinuousMap.id X) (rfl : (ContinuousMap.id X) x = x) = _
  rw [fgMapOfEq_rfl]
  ext a
  obtain ⟨γ⟩ := a
  change Path.Homotopic.Quotient.mk (γ.map continuous_id) = _
  rw [Path.map_id]
  rfl

omit [PathConnectedSpace X] in
private def fgHomeo {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  let f : C(X,Y) := ⟨e, e.continuous⟩
  let g : C(Y,X) := ⟨e.symm, e.symm.continuous⟩
  MulEquiv.ofBijective (FundamentalGroup.map f x) <| by
    have h₁ : g.comp f = ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
    have h₂ : f.comp g = ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
    let h := FundamentalGroup.mapOfEq g (x := e x) (e.symm_apply_apply x)
    have hleft : h.comp (FundamentalGroup.map f x) = MonoidHom.id _ := by
      change (FundamentalGroup.mapOfEq g (e.symm_apply_apply x)).comp
        (FundamentalGroup.map f x) = _
      rw [← fgMapOfEq_rfl, ← fgMapOfEq_comp]
      exact fgMapOfEq_id h₁ x _
    have hright : (FundamentalGroup.map f x).comp h = MonoidHom.id _ := by
      change (FundamentalGroup.map f x).comp
        (FundamentalGroup.mapOfEq g (e.symm_apply_apply x)) = _
      rw [← fgMapOfEq_rfl, ← fgMapOfEq_comp]
      exact fgMapOfEq_id h₂ (e x) _
    exact ⟨fun a b hab => by
      have := congrArg h hab
      exact (DFunLike.congr_fun hleft a).symm.trans (this.trans (DFunLike.congr_fun hleft b)),
      fun a => ⟨h a, DFunLike.congr_fun hright a⟩⟩

omit [PathConnectedSpace X] in
private lemma bundlePathConnected {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [ConnectedSpace B] [PathConnectedSpace F] [LocallyPathConnectedSpace X]
    (p : C(X,B)) (ht : ∀ b : B, ∃ t : Bundle.Trivialization F p, b ∈ t.baseSet) :
    PathConnectedSpace X := by
  choose t h using ht
  have ho : IsOpenMap p := by
    intro U hU
    have hU' : p '' U = ⋃ b, Prod.fst '' (t b) '' (U ∩ (t b).source) := by
      ext b
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hm := (t (p x)).mem_source.mpr (h (p x))
        exact mem_iUnion.mpr ⟨p x, t (p x) x, ⟨x,⟨hx,hm⟩,rfl⟩,
          (t (p x)).proj_toFun x hm⟩
      · intro hb
        obtain ⟨b', z, ⟨x, ⟨hx,hm⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hb
        exact ⟨x,hx,((t b').proj_toFun x hm).symm⟩
    rw [hU']
    exact isOpen_iUnion fun b => isOpenMap_fst _
      ((t b).toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hU.inter (t b).open_source) inter_subset_right)
  have hs : Function.Surjective p :=
    fun b => ((t b).proj_surjOn_baseSet (h b)).imp fun x hx => hx.2
  have hc (b : B) : IsConnected (p ⁻¹' {b}) := by
    rw [isConnected_iff_connectedSpace]
    exact ((t b).preimageSingletonHomeomorph (h b)).symm.surjective.connectedSpace
      ((t b).preimageSingletonHomeomorph (h b)).symm.continuous
  have hconn :=
    (ho.isQuotientMap p.continuous hs).isCoinducing.isConnected_preimage_of_isClosed
      hc isClosed_univ isConnected_univ
  letI : ConnectedSpace X := connectedSpace_iff_univ.mpr (by simpa using hconn)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

omit [PathConnectedSpace X] in
private lemma coverT2 {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (p : C(X,Y)) (cov : IsCoveringMap p) : T2Space X := by
  constructor
  intro a b hab
  by_cases h : p a = p b
  · exact cov.isSeparatedMap a b h hab
  · obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation h
    exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage p.continuous,hV.preimage p.continuous,
      ha,hb,hd.preimage p⟩

omit [PathConnectedSpace X] in
private lemma coverSecondCountable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    (p : C(X,Y)) (cov : IsCoveringMap p) (fin : ∀ y, Finite (p ⁻¹' {y} : Set X)) :
    SecondCountableTopology X := by
  choose disc U hm ho hp e he using fun y => cov y
  obtain ⟨J, hc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun y => (ho y).mem_nhds (hm y))
  letI : Countable J := hc.to_subtype
  have hU : ⋃ i : J, p ⁻¹' U i = univ := by
    simp only [iUnion_subtype, ← preimage_iUnion, hcov, preimage_univ]
  letI (i : J) : SecondCountableTopology (p ⁻¹' U i : Set X) := by
    letI : DiscreteTopology (p ⁻¹' {i.1} : Set X) := disc i
    letI : Finite (p ⁻¹' {i.1} : Set X) := fin i
    exact (e i).secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (ι := J) (U := fun i : J => p ⁻¹' U i) (fun i => hp i) hU

omit [PathConnectedSpace X] in
private def coverChartedSpace {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    [ChartedSpace M Y] (p : C(X,Y)) (cov : IsCoveringMap p) : ChartedSpace M X :=
  let c (x : X) :=
    (cov.isLocalHomeomorph.localInverseAt x).symm.trans (chartAt M (p x))
  { atlas := range c
    chartAt := c
    mem_chart_source := fun x => by
      change x ∈ ((cov.isLocalHomeomorph.localInverseAt x).symm.trans (chartAt M (p x))).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨cov.isLocalHomeomorph.self_mem_localInverseAt_target, by
        change (cov.isLocalHomeomorph.localInverseAt x).symm x ∈ (chartAt M (p x)).source
        rw [show ((cov.isLocalHomeomorph.localInverseAt x).symm : X → Y) = p from
          cov.isLocalHomeomorph.localInverseAt_symm x]
        exact mem_chart_source M _⟩
    chart_mem_atlas := fun x => mem_range_self x }

omit [PathConnectedSpace X] in
private lemma fgMap_comp_transport {Y : Type*} [TopologicalSpace Y]
    (p : C(X,Y)) {x x' : X} (h : x = x') :
    FundamentalGroup.mapOfEq p (congrArg p h) =
      (FundamentalGroup.map p x').comp (fgCongr h).toMonoidHom := by
  subst x'
  rw [fgMapOfEq_rfl]
  rfl

omit [PathConnectedSpace X] in
private lemma coverMapInj {Y : Type*} [TopologicalSpace Y]
    (q : C(X,Y)) (cov : IsCoveringMap q) {a : X} {b : Y} (h : q a = b) :
    Function.Injective (FundamentalGroup.mapOfEq q h) := by
  subst b
  rw [fgMapOfEq_rfl]
  exact cov.injective_path_homotopic_map _ _

omit [PathConnectedSpace X] in
private lemma fgMapOfEq_post {Y : Type*} [TopologicalSpace Y]
    (f : C(X,Y)) {x : X} {y z : Y} (h : f x = y) (k : y = z) :
    (fgCongr k).toMonoidHom.comp (FundamentalGroup.mapOfEq f h) =
      FundamentalGroup.mapOfEq f (h.trans k) := by
  subst z
  rfl

omit [PathConnectedSpace X] in
private lemma fgMapOfEq_pre {Y : Type*} [TopologicalSpace Y]
    (f : C(X,Y)) {x x' : X} {y : Y} (h : x = x') (k : f x' = y) :
    (FundamentalGroup.mapOfEq f k).comp (fgCongr h).toMonoidHom =
      FundamentalGroup.mapOfEq f ((congrArg f h).trans k) := by
  subst x'
  ext a
  rfl

omit [PathConnectedSpace X] in
private lemma fgMapOfEq_congr {Y : Type*} [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f = g) {x : X} {y : Y} (hf : f x = y) (hg : g x = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  subst g
  rfl

private lemma virtualSplit {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (i : A →* E) (p : E →* G) (hi : Function.Injective i)
    (hex : Function.MulExact i p)
    (lift : G → E) (factor : G → G → A)
    (hl : Function.RightInverse lift p) (h1 : lift 1 = 1)
    (hf : ∀ g h, i (factor g h) = lift g * lift h * (lift (g * h))⁻¹)
    (m : ℕ) (b : G → A)
    (hb : ∀ g h, (i (factor g h)) ^ m =
      i (b g) * (lift g * i (b h) * (lift g)⁻¹) * (i (b (g * h)))⁻¹)
    (hinj : Function.Injective (fun a : A => a ^ m))
    [Finite (A ⧸ (powMonoidHom m : A →* A).range)] :
    ∃ H : Subgroup E, Set.InjOn p H ∧ Finite (G ⧸ H.map p) := by
  classical
  have hpi (a : A) : p (i a) = 1 := (hex _).mpr ⟨_, rfl⟩
  have hα (g : G) (a : A) : ∃ a', i a' = lift g * i a * (lift g)⁻¹ :=
    (hex _).mp (by simp [hl g, hpi])
  let α (g : G) : A →* A :=
    { toFun := fun a => (hα g a).choose
      map_one' := hi (by rw [(hα g 1).choose_spec]; simp)
      map_mul' := fun a a' => hi (by
        rw [(hα g (a * a')).choose_spec, map_mul i ((hα g a).choose),
          (hα g a).choose_spec, (hα g a').choose_spec, map_mul]
        group) }
  have hαi (g : G) (a : A) : i (α g a) = lift g * i a * (lift g)⁻¹ :=
    (hα g a).choose_spec
  have hα1 : α 1 = MonoidHom.id A := by
    ext a
    apply hi
    rw [hαi, h1]
    simp
  have hk (e : E) : ∃ a, i a = e * (lift (p e))⁻¹ :=
    (hex _).mp (by simp [hl (p e)])
  let k (e : E) : A := (hk e).choose
  have hki (e : E) : i (k e) = e * (lift (p e))⁻¹ := (hk e).choose_spec
  have hka (a : A) : k (i a) = a := by
    apply hi
    simp [hki, hpi, h1]
  have hk_mul (e f : E) :
      k (e * f) = k e * α (p e) (k f) * factor (p e) (p f) := by
    apply hi
    simp only [map_mul, hki, hαi, hf]
    group
  have hfactor (g h : G) : factor g h ^ m = b g * α g (b h) * (b (g * h))⁻¹ := by
    apply hi
    simpa only [map_pow, map_mul, map_inv, hαi] using hb g h
  have hb1 : b 1 = 1 := by
    have hf1 : factor 1 1 = 1 := hi (by simp [hf, h1])
    simpa [hf1, hα1, mul_assoc] using (hfactor 1 1).symm
  let D (e : E) := k e ^ m * b (p e)
  have hDa (a : A) : D (i a) = a ^ m := by simp [D, hka, hpi, hb1]
  have hD1 : D 1 = 1 := by simpa using hDa 1
  have hD_mul (e f : E) : D (e * f) = D e * α (p e) (D f) := by
    simp only [D, hk_mul, mul_pow, hfactor, map_pow, map_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
    ac_rfl
  let H : Subgroup E :=
    { carrier := {e | D e = 1}
      one_mem' := hD1
      mul_mem' := fun {e f} he hf' => by
        change D (e * f) = 1
        rw [hD_mul, he, hf', map_one, mul_one]
      inv_mem' := fun {e} he => by
        change D e = 1 at he
        change D e⁻¹ = 1
        have h := hD_mul e⁻¹ e
        simpa only [inv_mul_cancel, hD1, he, map_one, mul_one] using h.symm }
  refine ⟨H, ?_, ?_⟩
  · intro e he f hf' hp
    have hker : ∃ a, i a = e⁻¹ * f := (hex _).mp (by simp [hp])
    obtain ⟨a, ha⟩ := hker
    have hmem : i a ∈ H := ha ▸ H.mul_mem (H.inv_mem he) hf'
    have hpow : a ^ m = 1 := (hDa a).symm.trans hmem
    have ha1 : a = 1 := hinj (by simpa using hpow)
    exact inv_mul_eq_one.mp (by simpa [ha1] using ha.symm)
  · let K := H.map p
    let P := (powMonoidHom m : A →* A).range
    let labels (q : G ⧸ K) : A ⧸ P := QuotientGroup.mk (D (lift q.out))
    apply Finite.of_injective labels
    intro q r hqr
    let e := lift q.out
    let f := lift r.out
    have hz : (D e)⁻¹ * D f ∈ P := QuotientGroup.eq.mp hqr
    obtain ⟨a, ha⟩ := hz
    change a ^ m = (D e)⁻¹ * D f at ha
    have hDinv : D e⁻¹ = (α (p e⁻¹) (D e))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc
        _ = D (e⁻¹ * e) := (hD_mul _ _).symm
        _ = 1 := by rw [inv_mul_cancel, hD1]
    have hDdiff : D (e⁻¹ * f) = (α (p e⁻¹) a)^m := by
      rw [hD_mul, hDinv, ← map_inv, ← map_mul, ← ha, map_pow]
    have hmem : i ((α (p e⁻¹) a)⁻¹) * (e⁻¹ * f) ∈ H := by
      change D _ = 1
      rw [hD_mul, hDa, hpi, hα1, MonoidHom.id_apply, hDdiff, inv_pow, inv_mul_cancel]
    have hK : q.out⁻¹ * r.out ∈ K := by
      refine ⟨i ((α (p e⁻¹) a)⁻¹) * (e⁻¹ * f), hmem, ?_⟩
      simp [hpi, e, f, hl q.out, hl r.out]
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
    exact QuotientGroup.eq.mpr hK

end
end OMA.TorusProof

namespace OMA.TorusProof

noncomputable section

private abbrev Torus (n : ℕ) := Fin n → UnitAddCircle
private abbrev RealTorus (n : ℕ) := Fin n → ℝ
private abbrev ZLattice := AddSubgroup.zmultiples (1 : ℝ)

private def torusHom (n : ℕ) : RealTorus n →+ Torus n where
  toFun r j := r j
  map_zero' := by ext; rfl
  map_add' := by intro r s; ext; rfl

private lemma torusHom_openQuotient (n : ℕ) : IsOpenQuotientMap (torusHom n) :=
  IsOpenQuotientMap.piMap (f := fun _ : Fin n => ((↑) : ℝ → UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

private def torusMap (n : ℕ) : C(RealTorus n, Torus n) :=
  ⟨torusHom n, (torusHom_openQuotient n).continuous⟩

private def torusKer (n : ℕ) : (torusHom n).ker ≃+ (Fin n → ZLattice) where
  toFun r j := ⟨r.1 j, (QuotientAddGroup.eq_zero_iff _).mp (congrFun r.2 j)⟩
  invFun r := ⟨fun j => (r j : ℝ), funext fun j => (QuotientAddGroup.eq_zero_iff _).mpr (r j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma torusKer_discrete (n : ℕ) : DiscreteTopology (torusHom n).ker := by
  let h : (torusHom n).ker ≃ₜ (Fin n → ZLattice) :=
    { toEquiv := (torusKer n).toEquiv
      continuous_toFun := continuous_pi fun j =>
        ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun j =>
        continuous_subtype_val.comp (continuous_apply j)).subtype_mk _ }
  exact h.symm.discreteTopology

private lemma torusCover (n : ℕ) :
    IsAddQuotientCoveringMap (torusMap n) (torusHom n).ker := by
  have hd : IsDiscrete ((torusHom n).ker : Set (RealTorus n)) :=
    ⟨torusKer_discrete n⟩
  exact (torusHom_openQuotient n).isQuotientMap
    |>.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      (f := torusHom n) hd

private def realInteger : ℤ ≃+ ZLattice :=
  let f : ℤ →+ ZLattice :=
    { toFun := fun z => ⟨(z : ℝ), z, by simp⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  AddEquiv.ofBijective f
    ⟨fun _ _ h => Int.cast_injective (α := ℝ) (congrArg Subtype.val h),
      fun ⟨r, z, hz⟩ => ⟨z, Subtype.ext (by change (z : ℝ) = r; simpa using hz)⟩⟩

private def torusGroup (n : ℕ) (t : Torus n) :
    FundamentalGroup (Torus n) t ≃* (Fin n → Multiplicative ℤ) := by
  let hr := (torusHom_openQuotient n).surjective t
  let h := (torusCover n).fundamentalGroupEquiv (⟨hr.choose, hr.choose_spec⟩ : torusMap n ⁻¹' {t})
  let h' : (Multiplicative (torusHom n).ker)ᵐᵒᵖ ≃* Multiplicative (torusHom n).ker :=
    { toEquiv := MulOpposite.opEquiv.symm
      map_mul' := fun a b => mul_comm _ _ }
  let h'' : Multiplicative (torusHom n).ker ≃* (Fin n → Multiplicative ℤ) :=
    ((torusKer n).trans (AddEquiv.piCongrRight fun _ => realInteger.symm)).toMultiplicative
  exact h.trans (h'.trans h'')

private lemma integerPowerQuotientFinite (m : ℕ) (hm : m ≠ 0) :
    Finite (Multiplicative ℤ ⧸ (powMonoidHom m : Multiplicative ℤ →* _).range) := by
  letI : NeZero m := ⟨hm⟩
  let P := (powMonoidHom m : Multiplicative ℤ →* Multiplicative ℤ).range
  let F (q : Multiplicative ℤ ⧸ P) : ZMod m := (q.out.toAdd : ZMod m)
  apply Finite.of_injective F
  intro a b hab
  have he : (m : ℤ) ∣ b.out.toAdd - a.out.toAdd :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hab
  obtain ⟨c,hc⟩ := he
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
  apply QuotientGroup.eq.mpr
  refine ⟨Multiplicative.ofAdd c, ?_⟩
  change (m • c : ℤ) = -a.out.toAdd + b.out.toAdd
  rw [nsmul_eq_mul, ← sub_eq_neg_add, hc]

private lemma latticePowerQuotientFinite (n m : ℕ) (hm : m ≠ 0) :
    Finite ((Fin n → Multiplicative ℤ) ⧸ (powMonoidHom m : (Fin n → Multiplicative ℤ) →* _).range) := by
  letI := integerPowerQuotientFinite m hm
  exact Finite.of_injective
    (QuotientGroup.mulEquivPiModRangePowMonoidHom (fun _ : Fin n => Multiplicative ℤ) m)
    (QuotientGroup.mulEquivPiModRangePowMonoidHom (fun _ : Fin n => Multiplicative ℤ) m).injective

end
end OMA.TorusProof

namespace OMA.TorusProof

universe u v w

private def SectionOn {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (r : E → B) (S : Set B) (f : B → E) : Prop :=
  ContinuousOn f S ∧ ∀ x ∈ S, r (f x) = x

private lemma extendSectionOn {B : Type u} {E : Type v} {F : Type w}
    [TopologicalSpace B] [NormalSpace B] [TopologicalSpace E]
    [TopologicalSpace F] [TietzeExtension.{u,w} F]
    (r : E → B) {A K U : Set B} (hA : IsClosed A) (hK : IsClosed K) (hKU : K ⊆ U)
    (e : U × F ≃ₜ (r ⁻¹' U)) (he : ∀ z, r (e z) = z.1)
    {f : B → E} (hf : SectionOn r A f) :
    ∃ g, SectionOn r (A ∪ K) g ∧ EqOn g f A := by
  classical
  have hin : MapsTo f (A ∩ K) (r ⁻¹' U) :=
    fun x hx => by
      change r (f x) ∈ U
      rw [hf.2 x hx.1]
      exact hKU hx.2
  let f' : C((A ∩ K : Set B), r ⁻¹' U) :=
    ⟨fun x => ⟨f x, hin x.2⟩,
      (continuousOn_iff_continuous_restrict.mp (hf.1.mono inter_subset_left)).subtype_mk _⟩
  let coords : C((A ∩ K : Set B), F) :=
    ⟨fun x => (e.symm (f' x)).2, (e.symm.continuous.comp f'.continuous).snd⟩
  obtain ⟨v, hv⟩ := coords.exists_extension' (hA.inter hK).isClosedEmbedding_subtypeVal
  let w : B → E := fun x => if h : x ∈ U then e (⟨x,h⟩, v x) else f x
  have hw : ContinuousOn w K := by
    rw [continuousOn_iff_continuous_restrict]
    have hw₀ : ∀ x : K, w x = e (⟨x,hKU x.2⟩, v x) := fun x => dif_pos (hKU x.2)
    change Continuous (fun x : K => w x)
    simp only [hw₀]
    exact continuous_subtype_val.comp (e.continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk (v.continuous.comp continuous_subtype_val)))
  have hwf : EqOn w f (A ∩ K) := by
    intro x hx
    have hcoords := congrFun hv ⟨x,hx⟩
    change v x = (e.symm (f' ⟨x,hx⟩)).2 at hcoords
    have hfst : (e.symm (f' ⟨x,hx⟩)).1 = (⟨x,hKU hx.2⟩ : U) := by
      apply Subtype.ext
      rw [← he, e.apply_symm_apply]
      exact hf.2 x hx.1
    change (if h : x ∈ U then (e (⟨x,h⟩, v x) : E) else f x) = f x
    rw [dif_pos (hKU hx.2), hcoords, ← hfst, Prod.mk.eta, e.apply_symm_apply]
    rfl
  let g := A.piecewise f w
  have hgA : EqOn g f A := fun x hx => if_pos hx
  have hgK : EqOn g w K := by
    intro x hx
    by_cases ha : x ∈ A
    · exact (hgA ha).trans (hwf ⟨ha,hx⟩).symm
    · exact if_neg ha
  refine ⟨g, ⟨(continuousOn_union_iff_of_isClosed hA hK).2
    ⟨hf.1.congr hgA, hw.congr hgK⟩, ?_⟩, hgA⟩
  rintro x (hx | hx)
  · rw [hgA hx, hf.2 x hx]
  · rw [hgK hx, show w x = (e (⟨x,hKU hx⟩,v x) : E) from dif_pos (hKU hx), he]

private lemma sectionOfClosedCover {B : Type u} {E : Type v} {F : Type w}
    [TopologicalSpace B] [NormalSpace B] [TopologicalSpace E] [Nonempty E]
    [TopologicalSpace F] [TietzeExtension.{u,w} F]
    (r : E → B) (K U : ℕ → Set B)
    (hK : ∀ k, IsClosed (K k)) (hfin : LocallyFinite K) (hcov : ⋃ k, K k = univ)
    (hKU : ∀ k, K k ⊆ U k) (e : ∀ k, U k × F ≃ₜ (r ⁻¹' U k))
    (he : ∀ k z, r (e k z) = z.1) :
    ∃ s : C(B,E), ∀ b, r (s b) = b := by
  classical
  let A : ℕ → Set B := Nat.rec ∅ (fun k A => A ∪ K k)
  have hA : ∀ k, IsClosed (A k) := by
    intro k
    induction k with
    | zero => exact isClosed_empty
    | succ k ih => exact ih.union (hK k)
  have hmono : Monotone A := monotone_nat_of_le_succ fun k => subset_union_left
  have hKA (k : ℕ) : K k ⊆ A (k+1) := subset_union_right
  let S (k : ℕ) := {f : B → E // SectionOn r (A k) f}
  let step (k : ℕ) (f : S k) :=
    extendSectionOn r (hA k) (hK k) (hKU k) (e k) (he k) f.2
  let stages : (k : ℕ) → S k := Nat.rec
    ⟨fun _ => Classical.choice inferInstance, continuousOn_empty _, by simp [A]⟩
    (fun k f => ⟨(step k f).choose, (step k f).choose_spec.1⟩)
  have hsucc (k : ℕ) : EqOn (stages (k+1)).1 (stages k).1 (A k) :=
    (step k (stages k)).choose_spec.2
  have hagree (k l : ℕ) (hkl : k ≤ l) : EqOn (stages l).1 (stages k).1 (A k) := by
    induction l, hkl using Nat.le_induction with
    | base => intro x hx; rfl
    | succ l hkl ih => exact ((hsucc l).mono (hmono hkl)).trans ih
  have hex (x : B) : ∃ k, x ∈ K k := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  let j (x : B) := (hex x).choose
  have hj (x : B) : x ∈ K (j x) := (hex x).choose_spec
  let s (x : B) := (stages (j x + 1)).1 x
  have hs (k : ℕ) : EqOn s (stages (k+1)).1 (K k) := by
    intro x hx
    rcases le_total (j x) k with h | h
    · exact (hagree _ _ (Nat.succ_le_succ h) (hKA _ (hj x))).symm
    · exact hagree _ _ (Nat.succ_le_succ h) (hKA _ hx)
  exact ⟨⟨s, hfin.continuous hcov hK fun k =>
      ((stages (k+1)).2.1.mono (hKA k)).congr (hs k)⟩,
    fun x => (stages (j x+1)).2.2 x (hKA _ (hj x))⟩

private lemma sectionOfTietzeFiber {B : Type u} {E : Type v} {F : Type w}
    [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B] [SecondCountableTopology B]
    [Nonempty B] [TopologicalSpace E] [Nonempty E] [TopologicalSpace F] [TietzeExtension.{u,w} F]
    (r : E → B)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : U × F ≃ₜ (r ⁻¹' U), ∀ z, r (e z) = z.1) :
    ∃ s : C(B,E), ∀ b, r (s b) = b := by
  classical
  choose U ho hm e he using hloc
  obtain ⟨J, hc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (ho x).mem_nhds (hm x))
  letI : Countable J := hc.to_subtype
  letI : Nonempty J := by
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ b)
    exact ⟨⟨i, (mem_iUnion.mp hi).choose⟩⟩
  obtain ⟨j, hj⟩ := exists_surjective_nat J
  let V (k : ℕ) := U (j k)
  have hV : univ ⊆ ⋃ k, V k := by
    intro b _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ b)
    obtain ⟨hiI, hiU⟩ := mem_iUnion.mp hi
    obtain ⟨k, hk⟩ := hj ⟨i,hiI⟩
    exact mem_iUnion.mpr ⟨k, by change b ∈ U (j k); rw [hk]; exact hiU⟩
  obtain ⟨ρ, hρ⟩ := BumpCovering.exists_isSubordinate isClosed_univ V (fun k => ho _) hV
  have hs : ⋃ k, tsupport (ρ k) = univ := eq_univ_of_forall fun b => by
    obtain ⟨k, hk⟩ := ρ.eventuallyEq_one' b (mem_univ b)
    exact mem_iUnion.mpr ⟨k, subset_closure (by change ρ k b ≠ 0; rw [show ρ k b = 1 from hk.eq_of_nhds]; exact one_ne_zero)⟩
  exact sectionOfClosedCover r (fun k => tsupport (ρ k)) V (fun _ => isClosed_closure)
    ρ.locallyFinite_tsupport hs hρ (fun k => e (j k)) (fun k => he (j k))

end OMA.TorusProof

namespace OMA.TorusProof

private lemma classMapSymm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X} (f : C(X,Y)) (γ : PathClass a b) :
    γ.symm.map f = (γ.map f).symm := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ => exact congrArg Path.Homotopic.Quotient.mk (Path.map_symm γ f.continuous)

end OMA.TorusProof

open OMA.S_mo_150701

namespace OMA.TorusProof

private lemma coveringTransport_inverse {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {c : C(E,X)} (hc : IsCoveringMap c)
    {l k : C(I,E)} (h : ∀ s, c (l s) = c (k (σ s))) (h₀ : l 0 = k 1) :
    l 1 = k 0 := by
  have eq := hc.eq_of_comp_eq l.continuous
    (k.continuous.comp unitInterval.continuous_symm) (funext h) 0 (by simpa using h₀)
  simpa using congrFun eq 1

private lemma productChartOfContraction {X B E D F : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
    [TopologicalSpace F]
    (p : C(X,B)) (q : C(D,B)) (c : C(E,X)) (r : C(E,D))
    (hc : IsCoveringMap c) (hq : IsCoveringMap q) (hr : q ∘ r = p ∘ c)
    (t : Bundle.Trivialization F p) (U : Set D)
    (a : C(U,t.baseSet)) (ha : ∀ u, (a u).1 = q u)
    (u₀ : U) (H : (ContinuousMap.const U u₀).Homotopy (ContinuousMap.id U)) :
    ∃ e : U × FiberAt r u₀ ≃ₜ (r ⁻¹' U), ∀ z, r (e z) = z.1 := by
  have hqr (e : E) : q (r e) = p (c e) := congrFun hr e
  let ce := t.sourceHomeomorphBaseSetProd
  let f : C(U × F,X) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(t.source,X)).comp
      ((⟨ce.symm, ce.symm.continuous⟩ : C(t.baseSet × F,t.source)).comp
        (a.prodMap (ContinuousMap.id F)))
  have hf (u : U) (w : F) : p (f (u,w)) = q u := by
    have h := congrArg (fun v : t.baseSet × F => (v.1 : B))
      (ce.apply_symm_apply (a u,w))
    change p (ce.symm (a u,w)).1 = q u
    dsimp only [ce] at h ⊢
    simpa only [Bundle.Trivialization.sourceHomeomorphBaseSetProd_apply, ha] using h
  have hsource (e : E) (u : U) (h : r e = u) : c e ∈ t.source :=
    t.mem_source.mpr (by rw [← hqr e, h, ← ha u]; exact (a u).2)
  let coord (e : E) (u : U) (h : r e = u) : F := (ce ⟨c e,hsource e u h⟩).2
  have hcoord (e : E) (u : U) (h : r e = u) : f (u,coord e u h) = c e := by
    have hfst : (ce ⟨c e,hsource e u h⟩).1 = a u := by
      apply Subtype.ext
      change (t.sourceHomeomorphBaseSetProd ⟨c e,hsource e u h⟩).1.1 = (a u).1
      rw [Bundle.Trivialization.sourceHomeomorphBaseSetProd_apply]
      change p (c e) = (a u).1
      rw [← hqr e, h, ha]
    change (ce.symm (a u, (ce ⟨c e,hsource e u h⟩).2)).1 = c e
    rw [← hfst, Prod.eta, ce.symm_apply_apply]
  have hcoord' (e : E) (u : U) (h : r e = u) (w : F) (hw : c e = f (u,w)) :
      coord e u h = w := by
    have hh : (⟨c e,hsource e u h⟩ : t.source) = ce.symm (a u,w) := Subtype.ext hw
    exact congrArg Prod.snd ((congrArg ce hh).trans (ce.apply_symm_apply _))
  let A := U × FiberAt r u₀
  let V := (r ⁻¹' U : Set E)
  let uf : C(A,U) := ContinuousMap.fst
  let ub : C(V,U) := ⟨fun z => ⟨r z,z.2⟩, (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ef : C(A,E) := ⟨fun z => z.2.1,continuous_subtype_val.comp continuous_snd⟩
  let eb : C(V,E) := ⟨Subtype.val,continuous_subtype_val⟩
  let wf : C(A,F) := ⟨fun z => coord z.2 u₀ z.2.2, continuous_snd.comp
    (ce.continuous.comp ((c.continuous.comp ef.continuous).subtype_mk _))⟩
  let wb : C(V,F) := ⟨fun z => coord z (ub z) rfl, continuous_snd.comp
    (ce.continuous.comp ((c.continuous.comp eb.continuous).subtype_mk _))⟩
  let FF : C(I × A,X) :=
    f.comp ((H.compContinuousMap uf).toContinuousMap.prodMk (wf.comp ContinuousMap.snd))
  let FB : C(I × V,X) :=
    f.comp ((H.symm.compContinuousMap ub).toContinuousMap.prodMk (wb.comp ContinuousMap.snd))
  have hf' (s : I) (z : A) : FF (s,z) = f (H (s,uf z), wf z) := rfl
  have hb' (s : I) (z : V) : FB (s,z) = f (H (σ s,ub z), wb z) := rfl
  have hf₀ (z : A) : FF (0,z) = c (ef z) := by
    rw [hf', H.apply_zero]
    exact hcoord z.2 u₀ z.2.2
  have hb₀ (z : V) : FB (0,z) = c (eb z) := by
    rw [hb', unitInterval.symm_zero, H.apply_one]
    exact hcoord z (ub z) rfl
  -- Lift the contraction and its reverse to obtain inverse maps on the fibers.
  let L := hc.liftHomotopy FF ef hf₀
  let M := hc.liftHomotopy FB eb hb₀
  have hL (s : I) (z : A) : c (L (s,z)) = f (H (s,uf z), wf z) :=
    (congrFun (hc.liftHomotopy_lifts FF ef hf₀) (s,z)).trans (hf' s z)
  have hM (s : I) (z : V) : c (M (s,z)) = f (H (σ s,ub z), wb z) :=
    (congrFun (hc.liftHomotopy_lifts FB eb hb₀) (s,z)).trans (hb' s z)
  have hLr (s : I) (z : A) : r (L (s,z)) = H (s,uf z) := by
    apply congrFun (hq.eq_of_comp_eq
      (r.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      (continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun s => (congrFun hr (L (s,z))).trans
        ((congrArg p (hL s z)).trans (hf _ _))) 0 ?_) s
    change r (L (0,z)) = (H (0,uf z)).1
    rw [show L (0,z) = ef z from hc.liftHomotopy_zero FF ef hf₀ z, H.apply_zero]
    exact z.2.2
  have hMr (s : I) (z : V) : r (M (s,z)) = H (σ s,ub z) := by
    apply congrFun (hq.eq_of_comp_eq
      (r.continuous.comp (M.continuous.comp (continuous_id.prodMk continuous_const)))
      (continuous_subtype_val.comp
        (H.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)))
      (funext fun s => (congrFun hr (M (s,z))).trans
        ((congrArg p (hM s z)).trans (hf _ _))) 0 ?_) s
    change r (M (0,z)) = (H (σ 0,ub z)).1
    rw [show M (0,z) = eb z from hc.liftHomotopy_zero FB eb hb₀ z, unitInterval.symm_zero, H.apply_one]
    rfl
  have hL₁ (z : A) : r (L (1,z)) = z.1 := (hLr 1 z).trans (by rw [H.apply_one]; rfl)
  have hM₁ (z : V) : r (M (1,z)) = u₀ := (hMr 1 z).trans (by rw [unitInterval.symm_one,H.apply_zero]; rfl)
  let l : C(A,V) := ⟨fun z => ⟨L (1,z), show r (L (1,z)) ∈ U by rw [hL₁ z]; exact z.1.2⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let k : C(V,A) := ub.prodMk ⟨fun z => ⟨M (1,z),hM₁ z⟩,
    (M.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hlk (z : A) : k (l z) = z := by
    have hU : ub (l z) = uf z := Subtype.ext (hL₁ z)
    have hw : wb (l z) = wf z := by
      apply hcoord' (l z) (ub (l z)) rfl (wf z)
      rw [hU, show c (l z).1 = f (H (1,uf z),wf z) from hL 1 z, H.apply_one]
      rfl
    refine Prod.ext hU (Subtype.ext ?_)
    change M (1,l z) = z.2.1
    rw [← show L (0,z) = z.2.1 from hc.liftHomotopy_zero FF ef hf₀ z]
    apply coveringTransport_inverse hc
      (l := ⟨fun s => M (s,l z), M.continuous.comp (continuous_id.prodMk continuous_const)⟩)
      (k := ⟨fun s => L (s,z), L.continuous.comp (continuous_id.prodMk continuous_const)⟩)
    · intro s
      change c (M (s,l z)) = c (L (σ s,z))
      rw [hM, hL, hU, hw]
    · exact hc.liftHomotopy_zero FB eb hb₀ (l z)
  have hkl (z : V) : l (k z) = z := by
    have hU : uf (k z) = ub z := rfl
    have hw : wf (k z) = wb z := by
      apply hcoord' (k z).2 u₀ (k z).2.2 (wb z)
      rw [show c (k z).2.1 = f (H (σ 1,ub z),wb z) from hM 1 z,
        unitInterval.symm_one,H.apply_zero]
      rfl
    apply Subtype.ext
    change L (1,k z) = z.1
    rw [← show M (0,z) = z.1 from hc.liftHomotopy_zero FB eb hb₀ z]
    apply coveringTransport_inverse hc
      (l := ⟨fun s => L (s,k z), L.continuous.comp (continuous_id.prodMk continuous_const)⟩)
      (k := ⟨fun s => M (s,z), M.continuous.comp (continuous_id.prodMk continuous_const)⟩)
    · intro s
      change c (L (s,k z)) = c (M (σ s,z))
      rw [hL, hM, hU, hw, unitInterval.symm_symm]
    · exact hc.liftHomotopy_zero FF ef hf₀ (k z)
  exact ⟨⟨⟨l,k,hlk,hkl⟩,l.continuous,k.continuous⟩,hL₁⟩

end OMA.TorusProof

namespace OMA.TorusProof

private lemma classCastTrans {X : Type*} [TopologicalSpace X]
    {a b c a' b' c' : X} (γ : PathClass a b) (δ : PathClass b c)
    (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (γ.cast ha hb).trans (δ.cast hb hc) = (γ.trans δ).cast ha hc := by
  subst a' b' c'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma classCastSymm {X : Type*} [TopologicalSpace X]
    {a b a' b' : X} (γ : PathClass a b) (ha : a' = a) (hb : b' = b) :
    (γ.cast ha hb).symm = γ.symm.cast hb ha := by
  subst a' b'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma classMapConst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {a b : X} (γ : PathClass a b) (y : Y) (hf : ∀ x, f x = y) :
    (γ.map f).cast (hf a).symm (hf b).symm = Path.Homotopic.Quotient.refl y := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_refl]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hf (γ s)))

private lemma classMapCastOfComp {E D B : Type*}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace B]
    (q : C(D,B)) (r : C(E,D)) (f : C(E,B)) (hf : f = q.comp r)
    {a b : E} (h : r b = r a) (h' : f b = f a) (γ : PathClass a b) (δ : PathClass a a)
    (hd : δ.map r = (γ.map r).cast rfl h.symm) :
    (γ.map f).cast rfl h'.symm = δ.map f := by
  subst f
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp,
    hd, Path.Homotopic.Quotient.map_cast]

private lemma connectedLiftFiber {X B E D : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
    [PathConnectedSpace E]
    (p : C(X,B)) (q : C(D,B)) (c : C(E,X)) (r : C(E,D))
    (hc : IsCoveringMap c) (hq : IsCoveringMap q) (hr : q ∘ r = p ∘ c)
    (e : E) (hs : Function.Surjective (FundamentalGroup.map r e))
    (hex : Function.MulExact (OMA.S_mo_150701.fiberInclusionOnFundamentalGroup p (c e))
      (FundamentalGroup.map p (c e)))
    [PathConnectedSpace (FiberAt p (p (c e)))] :
    PathConnectedSpace (FiberAt r (r e)) := by
  let a : FiberAt p (p (c e)) := ⟨c e,rfl⟩
  let e₀ : FiberAt r (r e) := ⟨e,rfl⟩
  let i : C(FiberAt p (p (c e)), X) := ⟨Subtype.val,continuous_subtype_val⟩
  have hpc : p.comp c = q.comp r := ContinuousMap.ext fun z => (congrFun hr z).symm
  have conn (z : FiberAt r (r e)) : Joined e₀ z := by
    have hz : p (c z) = p (c e) :=
      (congrFun hr z).symm.trans ((congrArg q z.2).trans (congrFun hr e))
    let b : FiberAt p (p (c e)) := ⟨c z,hz⟩
    let γ : PathClass e z := .mk (PathConnectedSpace.somePath e z.1)
    let δ : PathClass a b := .mk (PathConnectedSpace.somePath a b)
    -- Correct the difference between the two paths by a loop in the covering space.
    let g : FundamentalGroup X (c e) := (γ.map c).trans (δ.map i).symm
    obtain ⟨loopD, hloopD⟩ := hs (FundamentalGroup.fromPath ((γ.map r).cast rfl z.2.symm))
    let loopX := FundamentalGroup.map c e loopD
    have hγ : ((γ.map c).map p).cast rfl hz.symm = loopX.toPath.map p := by
      rw [← Path.Homotopic.Quotient.map_comp]
      change (γ.map (p.comp c)).cast rfl hz.symm = (loopD.toPath.map c).map p
      rw [← Path.Homotopic.Quotient.map_comp]
      exact classMapCastOfComp q r (p.comp c) hpc z.2 hz γ loopD.toPath hloopD
    have hδ : ((δ.map i).map p).cast rfl hz.symm = .refl (p (c e)) := by
      rw [← Path.Homotopic.Quotient.map_comp]
      exact classMapConst (p.comp i) δ (p (c e)) Subtype.property
    have hg : FundamentalGroup.map p (c e) g = FundamentalGroup.map p (c e) loopX := by
      change ((γ.map c).trans (δ.map i).symm).map p = loopX.toPath.map p
      rw [class_map_trans, classMapSymm]
      calc
        _ = (((γ.map c).map p).cast rfl hz.symm).trans
            ((((δ.map i).map p).cast rfl hz.symm).symm) := by
          rw [classCastSymm, classCastTrans, Path.Homotopic.Quotient.cast_rfl_rfl]
        _ = _ := by
          rw [hγ,hδ]
          change (1 : FundamentalGroup B (p (c e)))⁻¹ * FundamentalGroup.map p (c e) loopX =
            FundamentalGroup.map p (c e) loopX
          rw [inv_one,one_mul]
    obtain ⟨k,hk⟩ := (hex (g * loopX⁻¹)).mp (by rw [map_mul,map_inv,hg,mul_inv_cancel])
    have hg' : g = loopX.toPath.trans (k.toPath.map i) := by
      change (FundamentalGroup.map i a) k = g * loopX⁻¹ at hk
      change g = FundamentalGroup.map i a k * loopX
      rw [hk, mul_assoc, inv_mul_cancel, mul_one]
    have hγ' : γ.map c = loopX.toPath.trans ((k.toPath.trans δ).map i) := by
      rw [class_map_trans, ← Path.Homotopic.Quotient.trans_assoc, ← hg']
      change γ.map c = ((γ.map c).trans (δ.map i).symm).trans (δ.map i)
      simp [Path.Homotopic.Quotient.trans_assoc]
    have hmon : hc.monodromy ((k.toPath.trans δ).map i) ⟨e,rfl⟩ = ⟨z,rfl⟩ := by
      have he : hc.monodromy (loopD.toPath.map c) ⟨e,rfl⟩ = ⟨e,rfl⟩ :=
        hc.monodromy_map loopD.toPath
      have hz' := hc.monodromy_map (p := c) γ
      change hc.monodromy (γ.map c) ⟨e,rfl⟩ = ⟨z,rfl⟩ at hz'
      rw [hγ',hc.monodromy_trans_apply] at hz'
      change hc.monodromy ((k.toPath.trans δ).map i)
        (hc.monodromy (loopD.toPath.map c) ⟨e,rfl⟩) = ⟨z,rfl⟩ at hz'
      rwa [he] at hz'
    obtain ⟨τ,hτ⟩ : ∃ τ : Path a b, Path.Homotopic.Quotient.mk τ = k.toPath.trans δ :=
      Quotient.exists_rep _
    let pathX : Path (c e) (c z) := τ.map i.continuous
    let L := hc.liftPath pathX e pathX.source
    have hL (s : I) : c (L s) = (τ s).1 := congrFun (hc.liftPath_lifts pathX e pathX.source) s
    have hL₀ : L 0 = e := hc.liftPath_zero pathX e pathX.source
    have hL₁ : L 1 = z.1 := by
      rw [← hτ, ← Path.Homotopic.Quotient.mk_map] at hmon
      exact congrArg Subtype.val hmon
    have hLc (s : I) : r (L s) = r e := by
      rw [← hL₀]
      exact hq.const_of_comp (r.continuous.comp L.continuous)
        (fun t t' => ((congrFun hr (L t)).trans
          ((congrArg p (hL t)).trans (τ t).2)).trans
          (((congrFun hr (L t')).trans ((congrArg p (hL t')).trans (τ t').2)).symm)) s 0
    exact ⟨⟨⟨fun s => ⟨L s,hLc s⟩,L.continuous.subtype_mk _⟩,
      Subtype.ext hL₀,Subtype.ext hL₁⟩⟩
  exact ⟨⟨e₀⟩, fun a b => (conn a).symm.trans (conn b)⟩

end OMA.TorusProof

namespace OMA.TorusProof

private lemma fgMapComp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext a
  exact Path.Homotopic.Quotient.map_comp (p := a.toPath)

private lemma map_constant_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (hf : ∀ z, f z = f x) (g : FundamentalGroup X x) :
    FundamentalGroup.map f x g = 1 := by
  obtain ⟨γ⟩ := g
  change Path.Homotopic.Quotient.mk (γ.map f.continuous) =
    Path.Homotopic.Quotient.refl (f x)
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hf (γ s)))

private lemma universalLiftFiber {X B E D : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
    (p : C(X,B)) (q : C(D,B)) (c : C(E,X)) (r : C(E,D))
    (hc : IsCoveringMap c) (hq : IsCoveringMap q) (hr : q ∘ r = p ∘ c)
    (e : E) (hi : Function.Injective (FundamentalGroup.map r e))
    (hj : Function.Injective (OMA.S_mo_150701.fiberInclusionOnFundamentalGroup p (c e)))
    [PathConnectedSpace (FiberAt r (r e))]
    (n : ℕ) (h : FiberAt p (p (c e)) ≃ₜ Torus n) :
    Nonempty (RealTorus n ≃ₜ FiberAt r (r e)) := by
  let S : Set X := p ⁻¹' {p (c e)}
  let T : Set E := c ⁻¹' S
  let G := FiberAt r (r e)
  let Cₛ : C(T,S) := ⟨S.restrictPreimage c,
    (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcₛ : IsCoveringMap Cₛ := hc.restrictPreimage S
  let a : S := ⟨c e,rfl⟩
  let b : G := ⟨e,rfl⟩
  have hqr (z : E) : q (r z) = p (c z) := congrFun hr z
  let rd : C(T,FiberAt q (p (c e))) := ⟨fun z => ⟨r z, (hqr z).trans z.2⟩,
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  letI : DiscreteTopology (FiberAt q (p (c e))) := (hq (p (c e))).discreteTopology_fiber
  let d : FiberAt q (p (c e)) := ⟨r e,hqr e⟩
  let j : C(G,T) := ⟨fun z => ⟨z, (hqr z).symm.trans ((congrArg q z.2).trans (hqr e))⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hj' : IsEmbedding (j : G → T) :=
    (IsEmbedding.of_comp_iff (g := (Subtype.val : T → E)) IsEmbedding.subtypeVal).mp
      IsEmbedding.subtypeVal
  have hjr : range j = rd ⁻¹' {d} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact Subtype.ext w.2
    · intro hz
      have hz' : r z = r e := congrArg Subtype.val
        (show rd z = d from hz)
      exact ⟨⟨z,hz'⟩,Subtype.ext rfl⟩
  letI : LocallyPathConnectedSpace (Torus n) :=
    (torusHom_openQuotient n).isQuotientMap.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace S := h.isOpenEmbedding.locallyPathConnectedSpace
  letI : ChartedSpace S T := coverChartedSpace Cₛ hcₛ
  letI : LocallyPathConnectedSpace T := ChartedSpace.locallyPathConnectedSpace (H := S) T
  letI : LocallyPathConnectedSpace G :=
    (show IsOpenEmbedding (j : G → T) from
      ⟨hj',hjr.symm ▸ (isOpen_discrete _).preimage rd.continuous⟩).locallyPathConnectedSpace
  let ff := Cₛ.comp j
  let iₓ : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let iₑ : C(G,E) := ⟨Subtype.val,continuous_subtype_val⟩
  have hff (g : FundamentalGroup G b) : FundamentalGroup.map ff b g = 1 := by
    have heq := fgMapComp iₑ r b
    have hconst := map_constant_loop (r.comp iₑ) b (fun z => z.2) g
    rw [heq] at hconst
    have he₁ : FundamentalGroup.map iₑ b g = 1 := hi (hconst.trans (map_one _).symm)
    have hh : FundamentalGroup.map (iₓ.comp ff) b g = 1 := by
      change FundamentalGroup.map (c.comp iₑ) b g = 1
      rw [fgMapComp]
      change FundamentalGroup.map c e (FundamentalGroup.map iₑ b g) = 1
      rw [he₁,map_one]
    have hinj : Function.Injective (FundamentalGroup.map iₓ (ff b)) := hj
    apply hinj
    exact ((DFunLike.congr_fun (fgMapComp ff iₓ b) g).symm.trans hh).trans (map_one _).symm
  let ht : C(S,Torus n) := ⟨h,h.continuous⟩
  let ht' : C(Torus n,S) := ⟨h.symm,h.symm.continuous⟩
  let cov := (torusCover n).isCoveringMap
  obtain ⟨z₀,hz₀⟩ := (torusHom_openQuotient n).surjective (h a)
  have hz : torusMap n z₀ = ht (ff b) := hz₀
  have hrange : (FundamentalGroup.map (ht.comp ff) b).range ≤
      (FundamentalGroup.mapOfEq (torusMap n) hz).range := by
    rintro _ ⟨g,rfl⟩
    have hcomp := fgMapComp ff ht b
    refine ⟨1,?_⟩
    rw [map_one,hcomp]
    change 1 = FundamentalGroup.map ht (ff b) (FundamentalGroup.map ff b g)
    rw [hff,map_one]
  obtain ⟨K,⟨hK₀,hK⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts_of_range_le (f := ht.comp ff) (a₀ := b) hz hrange
  let iX : C(S,X) := iₓ
  let f : C(RealTorus n,X) := iX.comp (ht'.comp (torusMap n))
  have hf₀ : c e = f z₀ := by
    change c e = (h.symm (torusMap n z₀)).1
    exact (congrArg (fun w : S => w.1)
      ((congrArg h.symm hz).trans (h.symm_apply_apply (ff b)))).symm
  obtain ⟨L,⟨hL₀,hL⟩,_⟩ := hc.existsUnique_continuousMap_lifts f z₀ e hf₀
  have hFc (z : RealTorus n) : r (L z) = r e := by
    have hconst (z : RealTorus n) : q (r (L z)) = p (c e) :=
      (hqr (L z)).trans ((congrArg p (congrFun hL z)).trans (ht' (torusMap n z)).2)
    rw [← hL₀]
    exact hq.const_of_comp (r.continuous.comp L.continuous)
      (fun i j => (hconst i).trans (hconst j).symm) z z₀
  let L' : C(RealTorus n,G) := ⟨fun z => ⟨L z,hFc z⟩, L.continuous.subtype_mk _⟩
  have hbase : L' z₀ = b := Subtype.ext hL₀
  have hpL (z : RealTorus n) : ht (ff (L' z)) = torusMap n z := by
    change h (ff (L' z)) = torusMap n z
    rw [← h.apply_symm_apply (torusMap n z)]
    exact congrArg h (Subtype.ext (congrFun hL z))
  have hleft : (K : G → RealTorus n) ∘ L' = id := by
    apply cov.eq_of_comp_eq (K.continuous.comp L'.continuous) continuous_id
      (funext fun z => (congrFun hK (L' z)).trans (hpL z)) z₀
    exact (congrArg K hbase).trans hK₀
  have hright : (L' : RealTorus n → G) ∘ K = id := by
    have heq : (c : E → X) ∘ L ∘ K = c ∘ iₑ := by
      funext z
      change c (L (K z)) = c z
      calc
        c (L (K z)) = f (K z) := congrFun hL (K z)
        _ = c z := congrArg (fun w : S => w.1)
          ((congrArg h.symm (congrFun hK z)).trans (h.symm_apply_apply (ff z)))
    have he := hc.eq_of_comp_eq (L.continuous.comp K.continuous) iₑ.continuous heq b
      (by change L (K b) = e; rw [hK₀,hL₀])
    exact funext fun z => Subtype.ext (congrFun he z)
  exact ⟨⟨⟨L',K,congrFun hleft,congrFun hright⟩,L'.continuous,K.continuous⟩⟩

end OMA.TorusProof

namespace OMA.TorusProof

private def chartFiberHomeomorph {E D F : Type*}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace F]
    (r : C(E,D)) (U : Set D) (e : U × F ≃ₜ (r ⁻¹' U))
    (he : ∀ z, r (e z) = z.1) (b : U) : F ≃ₜ FiberAt r b := by
  let f (w : F) : FiberAt r b := ⟨e (b,w),he (b,w)⟩
  let j (z : FiberAt r b) : (r ⁻¹' U : Set E) :=
    ⟨z, show r z ∈ U by rw [z.2]; exact b.2⟩
  have hj (z : FiberAt r b) : (e.symm (j z)).1 = b := by
    apply Subtype.ext
    have h := he (e.symm (j z))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans z.2
  refine ⟨⟨f,fun z => (e.symm (j z)).2,?_,?_⟩,?_,?_⟩
  · intro w
    change (e.symm (e (b,w))).2 = w
    rw [e.symm_apply_apply]
  · intro z
    apply Subtype.ext
    change (e (b,(e.symm (j z)).2)).1 = z.1
    have hpair : (b,(e.symm (j z)).2) = e.symm (j z) := Prod.ext (hj z).symm rfl
    exact (congrArg (fun a => (e a).1) hpair).trans
      (congrArg Subtype.val (e.apply_symm_apply (j z)))
  · exact (continuous_subtype_val.comp (e.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _
  · exact continuous_snd.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))

private lemma chartsOfOneFiber {X B E D F R : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
    [TopologicalSpace F] [TopologicalSpace R] [PreconnectedSpace D]
    (p : C(X,B)) (q : C(D,B)) (c : C(E,X)) (r : C(E,D))
    (hc : IsCoveringMap c) (hq : IsCoveringMap q) (hr : q ∘ r = p ∘ c)
    (basis : CoverBasis D) (ht : ∀ b : B, ∃ t : Bundle.Trivialization F p, b ∈ t.baseSet)
    (d : D) (hd : Nonempty (R ≃ₜ FiberAt r d)) :
    ∀ b : D, ∃ U : Set D, IsOpen U ∧ b ∈ U ∧
      ∃ e : U × R ≃ₜ (r ⁻¹' U), ∀ z, r (e z) = z.1 := by
  have hcharts (b : D) : ∃ U : Set D, IsOpen U ∧ b ∈ U ∧
      ∃ u : U, ∃ e : U × FiberAt r u ≃ₜ (r ⁻¹' U), ∀ z, r (e z) = z.1 := by
    obtain ⟨t,hb⟩ := ht (q b)
    obtain ⟨U,hbU,hU⟩ := basis b (q ⁻¹' t.baseSet) (t.open_baseSet.preimage q.continuous) hb
    letI : ContractibleSpace U.carrier := U.contractible
    obtain ⟨u,⟨H⟩⟩ := id_nullhomotopic U.carrier
    let a : C(U.carrier,t.baseSet) :=
      ⟨fun z => ⟨q z,hU z.2⟩, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨e,he⟩ := productChartOfContraction p q c r hc hq hr t U.carrier a (fun _ => rfl) u H.symm
    exact ⟨U.carrier,U.isOpen_carrier,hbU,u,e,he⟩
  let Good : Set D := {b | Nonempty (R ≃ₜ FiberAt r b)}
  have hconst (U : Set D) (u : U) (e : U × FiberAt r u ≃ₜ (r ⁻¹' U))
      (he : ∀ z, r (e z) = z.1) (b b' : U) : (b : D) ∈ Good ↔ (b' : D) ∈ Good := by
    let h := (chartFiberHomeomorph r U e he b).symm.trans (chartFiberHomeomorph r U e he b')
    exact ⟨fun ⟨g⟩ => ⟨g.trans h⟩,fun ⟨g⟩ => ⟨g.trans h.symm⟩⟩
  have ho : IsOpen Good := isOpen_iff_forall_mem_open.mpr fun b hb => by
    obtain ⟨U,hU,hbU,u,e,he⟩ := hcharts b
    exact ⟨U,fun x hx => (hconst U u e he ⟨b,hbU⟩ ⟨x,hx⟩).mp hb,hU,hbU⟩
  have hclosed : IsClosed Good := ⟨isOpen_iff_forall_mem_open.mpr fun b hb => by
    obtain ⟨U,hU,hbU,u,e,he⟩ := hcharts b
    exact ⟨U,fun x hx hx' => hb ((hconst U u e he ⟨b,hbU⟩ ⟨x,hx⟩).mpr hx'),hU,hbU⟩⟩
  have hall := IsClopen.eq_univ ⟨hclosed,ho⟩ (show Good.Nonempty from ⟨d,hd⟩)
  intro b
  obtain ⟨U,hU,hbU,u,e,he⟩ := hcharts b
  have hu : (u : D) ∈ Good := by rw [hall]; exact mem_univ _
  obtain ⟨g⟩ : Nonempty (R ≃ₜ FiberAt r u) := hu
  exact ⟨U,hU,hbU,(Homeomorph.prodCongr (Homeomorph.refl U) g).trans e,fun z => he (z.1,g z.2)⟩

end OMA.TorusProof

open OMA.TorusProof OMA.S_mo_150701

theorem OMA.solution : type_of% @OMA.S_mo_150701.main := by
  intro X B dimX dimB n _ _ _ _ _ _ _ _ _ _ _ p x ht
  dsimp only
  intro hi hex hp htor
  classical
  let i := fiberInclusionOnFundamentalGroup p x
  let p₁ := FundamentalGroup.map p x
  obtain ⟨t, ht₀⟩ := ht (p x)
  let h := t.preimageSingletonHomeomorph ht₀
  let a := (fgHomeo h (⟨x,rfl⟩ : FiberAt p (p x))).trans (torusGroup n _)
  let j := i.comp a.symm.toMonoidHom
  rcases htor with ⟨lift,factor,hl,h1,hf,m,b,hm,hb⟩
  letI : Finite ((Fin n → Multiplicative ℤ) ⧸
      (powMonoidHom m : (Fin n → Multiplicative ℤ) →* _).range) :=
    latticePowerQuotientFinite n m hm.ne'
  have hj : Function.Injective j := hi.comp a.symm.injective
  have he : Function.MulExact j p₁ := by
    intro y
    change p₁ y = 1 ↔ y ∈ Set.range j
    rw [show p₁ y = 1 ↔ y ∈ Set.range i from hex y]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨a z, congrArg i (a.symm_apply_apply z)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨a.symm z,rfl⟩
  have hja (z : FundamentalGroup (FiberAt p (p x)) ⟨x,rfl⟩) :
      j (a z) = i z := congrArg i (a.symm_apply_apply z)
  obtain ⟨H,hH,hfin⟩ := virtualSplit j p₁ hj he lift (fun g k => a (factor g k))
    hl h1 (by simpa only [hja] using hf) m (a ∘ b) (by
      intro g k
      change j (a (factor g k)) ^ m =
        j (a (b g)) * (lift g * j (a (b k)) * (lift g)⁻¹) * (j (a (b (g * k))))⁻¹
      simpa only [hja] using hb g k)
    (pow_left_injective hm.ne')
  letI : LocallyPathConnectedSpace B :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin dimB)) B
  letI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin dimX)) X
  letI : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  letI : PathConnectedSpace X := bundlePathConnected p ht
  let cx := subgroupCover (coverBasis_charted (H := EuclideanSpace ℝ (Fin dimX))) x H
  let cb := subgroupCover (coverBasis_charted (H := EuclideanSpace ℝ (Fin dimB))) (p x) (H.map p₁)
  letI : TopologicalSpace cx.Total := cx.topology
  letI : TopologicalSpace cb.Total := cb.topology
  letI : PathConnectedSpace cx.Total := cx.pathConnected
  letI : PathConnectedSpace cb.Total := cb.pathConnected
  letI : ChartedSpace (EuclideanSpace ℝ (Fin dimX)) cx.Total :=
    coverChartedSpace cx.proj cx.isCover
  letI : ChartedSpace (EuclideanSpace ℝ (Fin dimB)) cb.Total :=
    coverChartedSpace cb.proj cb.isCover
  letI : LocallyPathConnectedSpace cx.Total :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin dimX)) cx.Total
  letI : LocallyPathConnectedSpace cb.Total :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin dimB)) cb.Total
  letI : LocallyCompactSpace cb.Total :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin dimB)) cb.Total
  letI : T2Space cb.Total := coverT2 cb.proj cb.isCover
  have hfinite (y : B) : Finite (FiberAt cb.proj y) := by
    letI := hfin
    exact Finite.of_equiv _ (cb.fibers y)
  letI : SecondCountableTopology cb.Total :=
    coverSecondCountable cb.proj cb.isCover hfinite
  have hsurj : Function.Surjective cb.proj := fun y =>
    ⟨(cb.fibers y (QuotientGroup.mk 1)).1, (cb.fibers y (QuotientGroup.mk 1)).2⟩
  let f := p.comp cx.proj
  let hpx : f cx.point.1 = p x := congrArg p cx.point.2
  let hcb : cb.proj cb.point.1 = f cx.point.1 := cb.point.2.trans hpx.symm
  let ax := FundamentalGroup.mapOfEq cx.proj cx.point.2
  let ab := FundamentalGroup.mapOfEq cb.proj cb.point.2
  let a' := FundamentalGroup.mapOfEq cb.proj hcb
  have hcomp : (fgCongr hpx).toMonoidHom.comp (FundamentalGroup.map f cx.point.1) =
      p₁.comp ax :=
    (congrArg (fun z => (fgCongr hpx).toMonoidHom.comp z)
      (fgMapOfEq_rfl f cx.point.1).symm).trans <|
    (fgMapOfEq_post f rfl hpx).trans
      ((fgMapOfEq_comp cx.proj p cx.point.2 rfl).trans
        (congrArg (fun z => z.comp ax) (fgMapOfEq_rfl p x)))
  have hcbr : (fgCongr hpx).toMonoidHom.comp a' = ab := fgMapOfEq_post cb.proj hcb hpx
  have hrange : (p₁.comp ax).range = ab.range := by
    rw [MonoidHom.range_comp]
    change ax.range.map p₁ = ab.range
    rw [show ax.range = H from cx.map_range, show ab.range = H.map p₁ from cb.map_range]
  have hreach : (FundamentalGroup.map f cx.point.1).range ≤ a'.range := by
    rintro _ ⟨γ,rfl⟩
    have hγ : ((fgCongr hpx).toMonoidHom.comp (FundamentalGroup.map f cx.point.1)) γ ∈ ab.range := by
      rw [hcomp, ← hrange]
      exact ⟨γ,rfl⟩
    obtain ⟨δ, hδ⟩ := hγ
    use δ
    apply (fgCongr hpx).injective
    exact (DFunLike.congr_fun hcbr δ).trans hδ
  obtain ⟨r,⟨hr₀,hr⟩, _⟩ := cb.isCover.existsUnique_continuousMap_lifts_of_range_le hcb hreach
  let ar := FundamentalGroup.mapOfEq r hr₀
  have hcomm : ab.comp ar = p₁.comp ax := by
    calc
      ab.comp ar = FundamentalGroup.mapOfEq (cb.proj.comp r)
          ((congrArg cb.proj hr₀).trans cb.point.2) := (fgMapOfEq_comp r cb.proj hr₀ cb.point.2).symm
      _ = FundamentalGroup.mapOfEq f hpx :=
        fgMapOfEq_congr (ContinuousMap.ext (congrFun hr)) _ _
      _ = p₁.comp ax := (fgMapOfEq_comp cx.proj p cx.point.2 rfl).trans
        (congrArg (fun z => z.comp ax) (fgMapOfEq_rfl p x))
  have hbij : Function.Bijective ar := by
    constructor
    · intro a b hab
      apply coverMapInj cx.proj cx.isCover cx.point.2
      apply hH
      · exact (congrArg (fun S : Subgroup (FundamentalGroup X x) => ax a ∈ S)
          cx.map_range).mp ⟨a,rfl⟩
      · exact (congrArg (fun S : Subgroup (FundamentalGroup X x) => ax b ∈ S)
          cx.map_range).mp ⟨b,rfl⟩
      · exact (DFunLike.congr_fun hcomm a).symm.trans
          ((congrArg ab hab).trans (DFunLike.congr_fun hcomm b))
    · intro y
      have hy : ab y ∈ (p₁.comp ax).range := by
        rw [hrange]
        exact ⟨y,rfl⟩
      obtain ⟨g,hg⟩ := hy
      exact ⟨g,coverMapInj cb.proj cb.isCover cb.point.2 ((DFunLike.congr_fun hcomm g).trans hg)⟩
  have hbij₀ : Function.Bijective (FundamentalGroup.map r cx.point.1) := by
    have h : (fgCongr hr₀).toMonoidHom.comp (FundamentalGroup.map r cx.point.1) = ar :=
      (congrArg (fun z => (fgCongr hr₀).toMonoidHom.comp z)
        (fgMapOfEq_rfl r cx.point.1).symm).trans (fgMapOfEq_post r rfl hr₀)
    have he (g : FundamentalGroup cx.Total cx.point.1) :
        FundamentalGroup.map r cx.point.1 g = (fgCongr hr₀).symm (ar g) :=
      (fgCongr hr₀).injective ((DFunLike.congr_fun h g).trans
        ((fgCongr hr₀).apply_symm_apply (ar g)).symm)
    rw [show (FundamentalGroup.map r cx.point.1 : _ → _) = (fgCongr hr₀).symm ∘ ar from funext he]
    exact (fgCongr hr₀).symm.bijective.comp hbij
  have htx : p (cx.proj cx.point.1) ∈ t.baseSet := by rw [cx.point.2]; exact ht₀
  let h₀ := t.preimageSingletonHomeomorph htx
  have hi₀ : Function.Injective (fiberInclusionOnFundamentalGroup p (cx.proj cx.point.1)) := by
    rw [cx.point.2]
    exact hi
  have hex₀ : Function.MulExact (fiberInclusionOnFundamentalGroup p (cx.proj cx.point.1))
      (FundamentalGroup.map p (cx.proj cx.point.1)) := by
    rw [cx.point.2]
    exact hex
  letI : PathConnectedSpace (FiberAt p (p (cx.proj cx.point.1))) :=
    h₀.symm.surjective.pathConnectedSpace h₀.symm.continuous
  letI : PathConnectedSpace (FiberAt r (r cx.point.1)) :=
    connectedLiftFiber p cb.proj cx.proj r cx.isCover cb.isCover hr cx.point.1 hbij₀.2 hex₀
  have hF := universalLiftFiber p cb.proj cx.proj r cx.isCover cb.isCover hr
    cx.point.1 hbij₀.1 hi₀ n h₀
  have hlocal := chartsOfOneFiber p cb.proj cx.proj r cx.isCover cb.isCover hr
    (coverBasis_charted (H := EuclideanSpace ℝ (Fin dimB))) ht (r cx.point.1) hF
  obtain ⟨s,hs⟩ := sectionOfTietzeFiber r hlocal
  refine ⟨cb.Total,cb.topology,cb.proj,cb.isCover,hsurj,hfinite,cx.proj.comp s,?_⟩
  intro y
  exact (congrFun hr (s y)).symm.trans (congrArg cb.proj (hs y))
