import OMAStatements.S_mo_288787

open Set Filter TopologicalSpace OMA.S_mo_288787
open scoped Topology

namespace OMA.P_mo_288787

private lemma denseSub {Y : Type} [TopologicalSpace Y] {S : Set Y} (hd : Dense S)
    (hy : Ccc Y) : Ccc S := by
  intro I U ho hn hp
  choose U' hU' he using fun i => isOpen_induced_iff.mp (ho i)
  apply hy I U' hU'
  · intro i
    obtain ⟨x,hx⟩ := hn i
    rw [← he i] at hx
    exact ⟨x.val,hx⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    obtain ⟨z,hz,hS⟩ := dense_iff_inter_open.mp hd _ ((hU' i).inter (hU' j)) ⟨x,hi,hj⟩
    have hi' : (⟨z,hS⟩ : S) ∈ U i := by rw [← he i]; exact hz.1
    have hj' : (⟨z,hS⟩ : S) ∈ U j := by rw [← he j]; exact hz.2
    exact Set.disjoint_left.mp (hp hij) hi' hj'

private lemma imageCcc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Ccc X) (f : X → Y) (hf : Continuous f) (hs : Function.Surjective f) : Ccc Y := by
  intro I U ho hn hp
  exact hX I (fun i => f ⁻¹' U i) (fun i => (ho i).preimage hf)
    (fun i => (hn i).preimage hs) (fun i j hij => (hp hij).preimage _)

private lemma prodCcc {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    [SeparableSpace P] (hX : Ccc X) : Ccc (X × P) := by
  classical
  obtain ⟨s,hsc,hs⟩ := exists_countable_dense P
  let := hsc.to_subtype
  intro I U ho hn hp
  have hd := (dense_univ : Dense (univ : Set X)).prod hs
  choose point hpoint using fun i => dense_iff_inter_open.mp hd _ (ho i) (hn i)
  let tag (i : I) : s := ⟨(point i).2,(hpoint i).2.2⟩
  have fiber (p : s) : Countable {i : I // tag i = p} := by
    let f := fun x : X => (x,p.val)
    apply hX _ (fun i : {i : I // tag i = p} => f ⁻¹' U i)
    · intro i
      exact (ho _).preimage (continuous_id.prodMk continuous_const)
    · intro i
      refine ⟨(point i).1,?_⟩
      have h := congrArg Subtype.val i.property
      change (point i.val).2 = p.val at h
      simpa [f, ← h] using (hpoint i.val).1
    · intro i j hij
      exact (hp (fun h => hij (Subtype.ext h))).preimage _
  let F (i : I) : Σ p : s, {i : I // tag i = p} := ⟨tag i,i,rfl⟩
  exact Function.Injective.countable (f := F) fun i j h => congrArg (fun s => s.2.val) h

private structure Split (L : Type) [LinearOrder L] where
  a : L
  mid : L
  b : L
  left : a < mid
  right : mid < b

private def rect {L : Type} [LinearOrder L] (s : Split L) : Set (L × L) :=
  Ioo s.a s.mid ×ˢ Ioo s.mid s.b

private lemma square {L : Type} [LinearOrder L] [DenselyOrdered L] [Nontrivial L]
    [TopologicalSpace L] [OrderTopology L] (hh : Ccc (L × L)) : SeparableSpace L := by
  classical
  let G := {s : Set (Split L) | s.PairwiseDisjoint rect}
  obtain ⟨s,hs⟩ := zorn_subset G (fun c hc hchain =>
    ⟨⋃₀ c, hchain.pairwise_sUnion.mpr (fun t ht => hc ht), fun t ht => subset_sUnion_of_mem ht⟩)
  have hcnt : Countable s := hh s (fun i => rect i.val)
    (fun i => isOpen_Ioo.prod isOpen_Ioo)
    (fun i => (nonempty_Ioo.mpr i.val.left).prod (nonempty_Ioo.mpr i.val.right))
    (fun i j hij => hs.prop i.property j.property (fun h => hij (Subtype.ext h)))
  refine ⟨range (fun i : s => i.val.mid),countable_range _, dense_of_exists_between ?_⟩
  intro a b hab
  obtain ⟨m,ham,hmb⟩ := exists_between hab
  let d : Split L := ⟨a,m,b,ham,hmb⟩
  by_contra hn
  have hh' : ∀ t ∈ s, Disjoint (rect d) (rect t) := by
    intro t ht
    rw [disjoint_left]
    intro z hz hzt
    exact hn ⟨t.mid,⟨⟨t,ht⟩,rfl⟩,hz.1.1.trans hzt.1.2,hzt.2.1.trans hz.2.2⟩
  have hins : insert d s ∈ G := Set.pairwiseDisjoint_insert.mpr
    ⟨hs.prop,fun t ht _ => hh' t ht⟩
  have hds : d ∈ s := hs.le_of_ge hins (subset_insert d s) (mem_insert d s)
  exact hn ⟨m,⟨⟨d,hds⟩,rfl⟩,ham,hmb⟩

end OMA.P_mo_288787

open OMA.P_mo_288787

theorem OMA.solution : type_of% @OMA.S_mo_288787.main := by
  classical
  intro L _ _ _ _ _ _ _ hc hn e
  let P := ℕ → ℝ
  let S : Set (L × P) := {z | ∀ᶠ n in atTop, z.2 n = e z.1}
  have hd : Dense S := by
    intro z
    let u (k : ℕ) : L × P := (z.1, fun n => if n < k then z.2 n else e z.1)
    have hlim : Tendsto u atTop (𝓝 z) := by
      apply Filter.Tendsto.prodMk_nhds tendsto_const_nhds
      apply tendsto_pi_nhds.mpr
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with k hk
      simp [hk]
    apply mem_closure_of_tendsto hlim
    filter_upwards with k
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [u,hn.not_gt]
  let proj (x : S) : P := x.val.2
  have hinj : Function.Injective proj := by
    intro x y he
    have h := (x.property.and y.property).exists
    obtain ⟨n,hx,hy⟩ := h
    exact Subtype.ext (Prod.ext (e.injective (hx.symm.trans ((congrFun he n).trans hy))) he)
  have hcproj : Continuous proj := continuous_snd.comp continuous_subtype_val
  have hdiag : IsGδ (diagonal S) := by
    have h := (isClosed_diagonal (X := P)).isGδ.preimage
      ((hcproj.comp continuous_fst).prodMk (hcproj.comp continuous_snd))
    convert h using 1
    ext p
    exact hinj.eq_iff.symm
  refine ⟨S,inferInstance,inferInstance,inferInstance,denseSub hd (prodCcc hc),hdiag,?_⟩
  intro hh
  let f := fun x : S => x.val.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have hs : Function.Surjective f := fun x => ⟨⟨(x,fun _ => e x),Eventually.of_forall fun _ => rfl⟩,rfl⟩
  exact hn (square (imageCcc hh (Prod.map f f) (hf.prodMap hf) (hs.prodMap hs)))

