import OMAStatements.S_mo_275318

open Set Function Topology ContinuousMap OMA.S_mo_275318

namespace OMA.P_mo_275318

universe u

variable {B C X D Y : Type u} [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]

lemma left_closed (A : Set B) (i : C(B,C)) (hA : IsClosed A) :
    IsClosedEmbedding (Double.jC A i) := by
  classical
  have hinj : Injective (Double.left A i) := by
    intro x y h
    exact Sum.inl.inj (congrArg Double.point h)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (Double.jC A i).continuous hinj
  intro S hS
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed (Double.left A i ⁻¹' (Double.left A i '' S))
    rw [preimage_image_eq S hinj]
    exact hS
  · have heq : Double.right A i ⁻¹' (Double.left A i '' S) = A ∩ i ⁻¹' S := by
      ext b
      by_cases hb : b ∈ A
      · simp [Double.right, hb, hinj.eq_iff]
      · simp [Double.right, hb, Double.left]
    change IsClosed (Double.right A i ⁻¹' (Double.left A i '' S))
    rw [heq]
    exact hA.inter (hS.preimage i.continuous)

variable {A : Set B} {i : C(B,C)} {f : C(B,X)}

noncomputable def glue (g : FixedOn A i f) : C(Double A i,X) where
  toFun d := d.point.elim g.val (fun b => f b.val)
  continuous_toFun := by
    classical
    apply continuous_coinduced_dom.mpr
    apply continuous_sum_dom.mpr
    refine ⟨g.val.continuous, ?_⟩
    have heq : (fun d : Double A i => d.point.elim g.val (fun b => f b.val)) ∘ Double.right A i = f := by
      funext b
      by_cases hb : b ∈ A
      · simpa [Double.right, hb, Double.left] using g.property b hb
      · simp [Double.right, hb]
    change Continuous ((fun d : Double A i => d.point.elim g.val (fun b => f b.val)) ∘ Double.right A i)
    rw [heq]
    exact f.continuous

@[simp] lemma glue_left (g : FixedOn A i f) (c : C) : glue g (Double.jC A i c) = g.val c := rfl

@[simp] lemma glue_right (g : FixedOn A i f) (b : B) : glue g (Double.jB A i b) = f b := by
  classical
  by_cases hb : b ∈ A
  · simpa [glue, Double.jB, Double.right, hb, Double.left] using g.property b hb
  · simp [glue, Double.jB, Double.right, hb]

lemma continuous_glue (hA : IsClosed A) : Continuous (glue (A := A) (i := i) (f := f)) := by
  apply continuous_compactOpen.mpr
  intro K hK U hU
  have heq : {g : FixedOn A i f | MapsTo (glue g) K U} =
      {g : FixedOn A i f | MapsTo g.val ((Double.jC A i) ⁻¹' K) U} ∩
      {g : FixedOn A i f | MapsTo f ((Double.jB A i) ⁻¹' K) U} := by
    ext g
    constructor
    · intro hg
      exact ⟨fun c hc => by simpa using hg hc, fun b hb => by simpa using hg hb⟩
    · rintro ⟨hg,hf⟩ d hd
      rcases d with ⟨c | b⟩
      · exact hg (show Double.jC A i c ∈ K from hd)
      · have hb : Double.jB A i b.val = (⟨Sum.inr b⟩ : Double A i) := by
          simp [Double.jB, Double.right, b.property]
        rw [← hb] at hd ⊢
        simpa using hf hd
  rw [heq]
  apply IsOpen.inter
  · exact (isOpen_setOfPred_mapsTo ((left_closed A i hA).isCompact_preimage hK) hU).preimage continuous_subtype_val
  · classical
    by_cases h : MapsTo f ((Double.jB A i) ⁻¹' K) U <;> simp [h]

lemma compact_family {T : Type*} [TopologicalSpace T] (p : T → C(C,D))
    (hp : Continuous p) (J : Set T) (hJ : IsCompact J) (K : Set C) (hK : IsCompact K) :
    IsCompact (⋃ t ∈ J, p t '' K) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcover
  let V (s : Finset ι) := {t : T | MapsTo (p t) K (⋃ j ∈ s, U j)}
  have hv (s : Finset ι) : IsOpen (V s) :=
    (isOpen_setOfPred_mapsTo hK (isOpen_biUnion fun j _ => hU j)).preimage hp
  have hc : J ⊆ ⋃ s, V s := by
    intro t ht
    obtain ⟨s,hs⟩ := (hK.image (p t).continuous).elim_finite_subcover U hU
      (fun x hx => hcover (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht,hx⟩⟩))
    exact mem_iUnion.mpr ⟨s, mapsTo_iff_image_subset.mpr hs⟩
  obtain ⟨S,hS⟩ := hJ.elim_finite_subcover V hv hc
  refine ⟨S.biUnion id, ?_⟩
  intro x hx
  simp only [mem_iUnion] at hx
  obtain ⟨t, ht, c, hc, rfl⟩ := hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hS ht)
  obtain ⟨hsS,hst⟩ := mem_iUnion.mp hs
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hst hc)
  obtain ⟨hjs,hcj⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨s,hsS,hjs⟩,hcj⟩⟩

lemma continuous_param_comp (p : unitInterval → C(C,D)) (hp : Continuous p)
    (q : Y → C(D,X)) (hq : Continuous q) :
    Continuous (fun z : unitInterval × Y => (q z.2).comp (p z.1)) := by
  apply continuous_compactOpen.mpr
  intro K hK U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,y⟩ ht
  let W := {v : unitInterval | MapsTo (p v) K ((q y) ⁻¹' U)}
  have hW : IsOpen W := (isOpen_setOfPred_mapsTo hK (hU.preimage (q y).continuous)).preimage hp
  obtain ⟨J,hJ,htJ,hJW⟩ := exists_compact_subset hW (show t ∈ W from ht)
  let L := ⋃ v ∈ J, p v '' K
  have hL : IsCompact L := compact_family p hp J hJ K hK
  have hy : MapsTo (q y) L U := by
    intro d hd
    simp only [L, mem_iUnion] at hd
    obtain ⟨v,hv,c,hc,rfl⟩ := hd
    exact hJW hv hc
  have ho : IsOpen {w : Y | MapsTo (q w) L U} :=
    (isOpen_setOfPred_mapsTo hL hU).preimage hq
  apply Filter.mem_of_superset (prod_mem_nhds (isOpen_interior.mem_nhds htJ) (ho.mem_nhds hy))
  rintro ⟨v,w⟩ ⟨hv,hw⟩ c hc
  exact hw (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨interior_subset hv,mem_image_of_mem _ hc⟩⟩)

lemma sufficient (A : Set B) (i : C(B,C)) (hA : IsClosed A) (h : FoldCriterion A i)
    (f : C(B,X)) : ∃ e : ContinuousMap.HomotopyEquiv (FixedOn univ i f) (FixedOn A i f),
    e.toFun = OMA.S_mo_275318.inclusion f := by
  classical
  obtain ⟨s,hp,hq⟩ := h
  let p := hp.symm.somePath
  let q := hq.symm.somePath
  let r : C(FixedOn A i f, FixedOn univ i f) :=
    ⟨fun g => ⟨(glue g).comp s.val, fun b _ => by
      change glue g (s.val (i b)) = f b
      rw [s.property b (mem_univ b), glue_right]⟩,
      ((continuous_precomp s.val).comp (continuous_glue hA)).subtype_mk _⟩
  refine ⟨⟨OMA.S_mo_275318.inclusion f, r, ?_, ?_⟩, rfl⟩
  · let H (z : unitInterval × FixedOn univ i f) : FixedOn univ i f :=
      ⟨z.2.val.comp (q z.1).val, fun b _ => by
        change z.2.val ((q z.1).val (i b)) = f b
        rw [(q z.1).property b (mem_univ b)]
        exact z.2.property b (mem_univ b)⟩
    have hH : Continuous H := (continuous_param_comp (fun t => (q t).val)
      (continuous_subtype_val.comp q.continuous) Subtype.val continuous_subtype_val).subtype_mk _
    refine ⟨⟨⟨H,hH⟩, ?_, ?_⟩⟩
    · intro g
      apply Subtype.ext
      ext c
      change g.val ((q 0).val c) = glue (OMA.S_mo_275318.inclusion f g) (s.val c)
      rw [q.source]
      change g.val (Double.fold A i (s.val c)) = _
      rcases s.val c with ⟨d | b⟩
      · rfl
      · exact g.property b.val (mem_univ _)
    · intro g
      apply Subtype.ext
      ext c
      change g.val ((q 1).val c) = g.val c
      rw [q.target]
      rfl
  · let H (z : unitInterval × FixedOn A i f) : FixedOn A i f :=
      ⟨(glue z.2).comp (p z.1).val, fun b hb => by
        change glue z.2 ((p z.1).val (i b)) = f b
        rw [(p z.1).property b hb, glue_right]⟩
    have hH : Continuous H := (continuous_param_comp (fun t => (p t).val)
      (continuous_subtype_val.comp p.continuous) glue (continuous_glue hA)).subtype_mk _
    refine ⟨⟨⟨H,hH⟩, ?_, ?_⟩⟩
    · intro g
      apply Subtype.ext
      ext c
      change glue g ((p 0).val c) = glue g (s.val c)
      rw [p.source]
      rfl
    · intro g
      apply Subtype.ext
      ext c
      change glue g ((p 1).val c) = g.val c
      rw [p.target]
      exact glue_left g c

end OMA.P_mo_275318

open OMA.P_mo_275318

theorem OMA.solution : type_of% @OMA.S_mo_275318.main := by
  intro B C _ _ A i hA hi
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨s, hp⟩ := (h (Double A i) (Double.jB A i)).1 (firstMap A i)
    let F : FixedOn A i (Double.jB A i) → FixedOn A i i :=
      fun g => ⟨(Double.fold A i).comp g.val, fun b hb => by
        change Double.fold A i (g.val (i b)) = i b
        rw [g.property b hb]
        simp [Double.fold, Double.jB, Double.right, hb, Double.left]⟩
    have hF : Continuous F := ((continuous_postcomp (Double.fold A i)).comp continuous_subtype_val).subtype_mk _
    have hpath := hp.symm.map hF
    have he : F (firstMap A i) = OMA.S_mo_275318.inclusion i (identityMap i) := by
      apply Subtype.ext
      ext c
      rfl
    rw [he] at hpath
    exact ⟨s,hp.symm,(h C i).2 _ _ hpath⟩
  · intro h X _ f
    obtain ⟨e,he⟩ := sufficient A i hA h f
    rw [← he]
    constructor
    · intro x
      obtain ⟨H⟩ := e.right_inv
      exact ⟨e.invFun x, ⟨⟨⟨fun t => H (t,x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.map_zero_left x, H.map_one_left x⟩⟩⟩
    · intro y z hyz
      obtain ⟨H⟩ := e.left_inv
      have hh (v : FixedOn univ i f) : Joined (e.invFun (e.toFun v)) v :=
        ⟨⟨⟨fun t => H (t,v), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          H.map_zero_left v, H.map_one_left v⟩⟩
      exact (hh y).symm.trans ((hyz.map e.invFun.continuous).trans (hh z))
  · intro h X _ f
    exact sufficient A i hA h f
