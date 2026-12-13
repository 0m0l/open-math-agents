import OMAStatements.S_mo_73171

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite
open scoped Classical
open OMA.S_mo_73171

namespace OMA.P_mo_73171

abbrev I : Type 0 := ℕ ⊕ (ℕ → Bool)

abbrev YType : Type 0 := I → Bool

def XSet : Set YType := {x | ∀ i j, x i = true → x j = true → i = j}

lemma isClosed_XSet : IsClosed XSet := by
  rw [← isOpen_compl_iff]
  have h : XSetᶜ = ⋃ (i : I) (j : I) (_ : i ≠ j), {x : YType | x i = true ∧ x j = true} := by
    ext x
    simp only [Set.mem_compl_iff, XSet, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    push_neg
    constructor
    · rintro ⟨i, j, hi, hj, hij⟩; exact ⟨i, j, hij, hi, hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩; exact ⟨i, j, hi, hj, hij⟩
  rw [h]
  refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => ?_
  have hi : IsOpen ((fun x : YType => x i) ⁻¹' ({true} : Set Bool)) :=
    (isOpen_discrete _).preimage (continuous_apply i)
  have hj : IsOpen ((fun x : YType => x j) ⁻¹' ({true} : Set Bool)) :=
    (isOpen_discrete _).preimage (continuous_apply j)
  exact hi.inter hj

abbrev XType : Type 0 := XSet

abbrev Y : TopCat.{0} := TopCat.of YType

abbrev X : TopCat.{0} := TopCat.of XType

def f : X ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def U₁ : Opens X :=
  ⟨{x : XType | ∃ n : ℕ, x.1 (Sum.inl n) = true}, by
    have h : {x : XType | ∃ n : ℕ, x.1 (Sum.inl n) = true} =
        ⋃ n : ℕ, (fun x : XType => x.1 (Sum.inl n)) ⁻¹' ({true} : Set Bool) := by
      ext x; simp
    rw [h]
    exact isOpen_iUnion fun n =>
      (isOpen_discrete _).preimage ((continuous_apply (Sum.inl n)).comp continuous_subtype_val)⟩

def U₂ : Opens X :=
  ⟨{x : XType | ∃ g : ℕ → Bool, x.1 (Sum.inr g) = true}, by
    have h : {x : XType | ∃ g : ℕ → Bool, x.1 (Sum.inr g) = true} =
        ⋃ g : ℕ → Bool, (fun x : XType => x.1 (Sum.inr g)) ⁻¹' ({true} : Set Bool) := by
      ext x; simp
    rw [h]
    exact isOpen_iUnion fun g =>
      (isOpen_discrete _).preimage ((continuous_apply (Sum.inr g)).comp continuous_subtype_val)⟩

lemma U₁_inf_U₂ : U₁ ⊓ U₂ = ⊥ := by
  ext x
  simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨n, hn⟩, ⟨g, hg⟩⟩
  have := x.2 (Sum.inl n) (Sum.inr g) hn hg
  cases this

noncomputable def eInl (n : ℕ) : XType :=
  ⟨fun i => decide (i = Sum.inl n), by
    intro i j hi hj
    simp only [decide_eq_true_eq] at hi hj
    exact hi.trans hj.symm⟩

noncomputable def eInr (g : ℕ → Bool) : XType :=
  ⟨fun i => decide (i = Sum.inr g), by
    intro i j hi hj
    simp only [decide_eq_true_eq] at hi hj
    exact hi.trans hj.symm⟩

lemma eInl_mem_U₁ (n : ℕ) : eInl n ∈ U₁ := ⟨n, by simp [eInl]⟩

lemma eInr_mem_U₂ (g : ℕ → Bool) : eInr g ∈ U₂ := ⟨g, by simp [eInr]⟩

lemma not_disjoint_open_nhds (V₁ V₂ : Set YType) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h₁ : ∀ x ∈ U₁, x.1 ∈ V₁) (h₂ : ∀ x ∈ U₂, x.1 ∈ V₂) :
    (V₁ ∩ V₂).Nonempty := by
  have hF : ∀ n : ℕ, ∃ F : Finset I,
      ∀ y : YType, (∀ j ∈ F, y j = (eInl n).1 j) → y ∈ V₁ := by
    intro n
    obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hV₁ (eInl n).1 (h₁ (eInl n) (eInl_mem_U₁ n))
    refine ⟨F, fun y hy => hsub fun j hj => ?_⟩
    rw [hy j hj]
    exact (hu j hj).2
  choose F hF using hF
  have hS_count : (⋃ n : ℕ, (F n : Set I)).Countable :=
    Set.countable_iUnion fun n => (F n).countable_toSet
  have hpre_count : (Sum.inr ⁻¹' (⋃ n : ℕ, (F n : Set I))).Countable :=
    hS_count.preimage Sum.inr_injective
  have hex_g : ∃ g : ℕ → Bool, ∀ n : ℕ, Sum.inr g ∉ F n := by
    by_contra hall
    push_neg at hall
    have huniv : (Set.univ : Set (ℕ → Bool)).Countable := by
      refine hpre_count.mono fun g _ => ?_
      obtain ⟨n, hn⟩ := hall g
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    haveI : Countable (ℕ → Bool) := Set.countable_univ_iff.mp huniv
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    let d : ℕ → Bool := fun k => !(e k k)
    obtain ⟨k, hk⟩ := he d
    have hkk : e k k = d k := congrFun hk k
    exact Bool.eq_not_self (e k k) |>.mp hkk
  obtain ⟨g, hg⟩ := hex_g
  obtain ⟨G, u, hu, hsub⟩ := isOpen_pi_iff.mp hV₂ (eInr g).1 (h₂ (eInr g) (eInr_mem_U₂ g))
  have hex_n : ∃ n : ℕ, Sum.inl n ∉ G := by
    let Gn : Finset ℕ := G.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset Gn
    refine ⟨n, fun hmem => hn ?_⟩
    exact Finset.mem_preimage.mpr hmem
  obtain ⟨n, hn⟩ := hex_n
  let y : YType := fun i => decide (i = Sum.inl n ∨ i = Sum.inr g)
  refine ⟨y, ?_, ?_⟩
  · apply hF n
    intro j hj
    have hjg : j ≠ Sum.inr g := fun h => hg n (h ▸ hj)
    simp [y, eInl, hjg]
  · apply hsub
    intro j hj
    have hjn : j ≠ Sum.inl n := fun h => hn (h ▸ hj)
    have hyj : y j = (eInr g).1 j := by simp [y, eInr, hjn]
    rw [hyj]
    exact (hu j hj).2

def lcPresheaf : Y.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (LocallyConstant ↥(unop U) ℤ)
  map {U V} h := AddCommGrpCat.ofHom
    { toFun := fun s =>
        ⟨fun x => s ⟨x.1, h.unop.le x.2⟩,
          s.isLocallyConstant.comp_continuous (continuous_inclusion h.unop.le)⟩
      map_zero' := by ext x; rfl
      map_add' := fun _ _ => by ext x; rfl }
  map_id U := by ext s x; rfl
  map_comp _ _ := by ext s x; rfl

lemma isSheaf_lcPresheaf : lcPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sf' : ∀ i : ι, LocallyConstant ↥(U i) ℤ := fun i => sf i
  choose idx hidx using fun x : ↥(iSup U) => Opens.mem_iSup.mp x.2
  let gfun : ↥(iSup U) → ℤ := fun x => sf' (idx x) ⟨x.1, hidx x⟩
  have hgloc : IsLocallyConstant gfun := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let i := idx x
    have hmem : x.1 ∈ (U i : Set YType) := hidx x
    have hsf_loc := (sf' i).isLocallyConstant
    rw [IsLocallyConstant.iff_eventually_eq] at hsf_loc
    have hev := hsf_loc ⟨x.1, hmem⟩
    rw [eventually_nhds_iff] at hev ⊢
    obtain ⟨t, ht_eq, ht_open, hx_t⟩ := hev
    refine ⟨{z : ↥(iSup U) | ∃ hz : z.1 ∈ (U i : Set YType), ⟨z.1, hz⟩ ∈ t}, ?_, ?_, ?_⟩
    · rintro z ⟨hz, hzt⟩
      have hcomp := hsf (idx z) i
      have hval : sf' (idx z) ⟨z.1, hidx z⟩ = sf' i ⟨z.1, hz⟩ := by
        have := congrArg (fun (k : LocallyConstant ↥(U (idx z) ⊓ U i) ℤ) =>
          k ⟨z.1, ⟨hidx z, hz⟩⟩) hcomp
        exact this
      exact hval.trans (ht_eq ⟨z.1, hz⟩ hzt)
    · rw [isOpen_induced_iff] at ht_open ⊢
      obtain ⟨w, hw_open, hw_eq⟩ := ht_open
      refine ⟨w ∩ (U i : Set YType), hw_open.inter (U i).isOpen, ?_⟩
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hzw, hzi⟩
        refine ⟨hzi, ?_⟩
        have : (⟨z.1, hzi⟩ : ↥(U i)) ∈ Subtype.val ⁻¹' w := hzw
        rwa [hw_eq] at this
      · rintro ⟨hzi, hzt⟩
        refine ⟨?_, hzi⟩
        have : (⟨z.1, hzi⟩ : ↥(U i)) ∈ Subtype.val ⁻¹' w := by rwa [hw_eq]
        exact this
    · exact ⟨hmem, hx_t⟩
  refine ⟨(⟨gfun, hgloc⟩ : LocallyConstant ↥(iSup U) ℤ), ?_, ?_⟩
  · intro i
    apply LocallyConstant.ext
    intro x
    have hcomp := hsf (idx ⟨x.1, (Opens.leSupr U i).le x.2⟩) i
    have := congrArg (fun (k : LocallyConstant ↥(U (idx ⟨x.1, (Opens.leSupr U i).le x.2⟩) ⊓ U i) ℤ) =>
      k ⟨x.1, ⟨hidx ⟨x.1, (Opens.leSupr U i).le x.2⟩, x.2⟩⟩) hcomp
    exact this
  · intro s hs
    apply LocallyConstant.ext
    intro x
    have := congrArg (fun (k : LocallyConstant ↥(U (idx x)) ℤ) => k ⟨x.1, hidx x⟩) (hs (idx x))
    exact this

def F : Y.Sheaf AddCommGrpCat.{0} := ⟨lcPresheaf, isSheaf_lcPresheaf⟩

instance isFiltered_costructuredArrow (W : Opens X) :
    IsFiltered (CostructuredArrow (Opens.map f).op (op W)) where
  cocone_objs c₁ c₂ := by
    let V : Opens Y := c₁.left.unop ⊓ c₂.left.unop
    have hV : W ≤ (Opens.map f).obj V := le_inf c₁.hom.unop.le c₂.hom.unop.le
    let Z : CostructuredArrow (Opens.map f).op (op W) :=
      CostructuredArrow.mk (Y := op V) (homOfLE hV).op
    refine ⟨Z, ?_, ?_, trivial⟩
    · exact CostructuredArrow.homMk (homOfLE inf_le_left).op (by subsingleton)
    · exact CostructuredArrow.homMk (homOfLE inf_le_right).op (by subsingleton)
  cocone_maps c₁ c₂ g₁ g₂ := ⟨c₂, 𝟙 c₂, by ext; subsingleton⟩
  nonempty := ⟨CostructuredArrow.mk (Y := op (⊤ : Opens Y))
    (homOfLE (le_top : W ≤ (Opens.map f).obj ⊤)).op⟩

noncomputable def P : X.Presheaf AddCommGrpCat.{0} :=
  (TopCat.Presheaf.pullback AddCommGrpCat f).obj F.presheaf

noncomputable def evalHom {W : Opens X} (x : XType) (hx : x ∈ W) :
    P.obj (op W) ⟶ AddCommGrpCat.of ℤ :=
  ((Opens.map f).op.leftKanExtensionObjIsoColimit F.presheaf (op W)).hom ≫
    colimit.desc (CostructuredArrow.proj (Opens.map f).op (op W) ⋙ F.presheaf)
      { pt := AddCommGrpCat.of ℤ
        ι :=
          { app := fun c => AddCommGrpCat.ofHom
              { toFun := fun s => s ⟨x.1, c.hom.unop.le hx⟩
                map_zero' := rfl
                map_add' := fun _ _ => rfl }
            naturality := fun {c₁ c₂} g => by
              ext s
              rfl } }

lemma evalHom_comp_leg {W : Opens X} (x : XType) (hx : x ∈ W)
    (c : CostructuredArrow (Opens.map f).op (op W))
    (s : LocallyConstant ↥(unop c.left) ℤ) :
    evalHom x hx
      ((((Opens.map f).op.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) s) =
      s ⟨x.1, c.hom.unop.le hx⟩ := by
  let L := (Opens.map f).op
  have h1 : ((L.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) ≫
      evalHom x hx =
      AddCommGrpCat.ofHom
        { toFun := fun t : LocallyConstant ↥(unop c.left) ℤ => t ⟨x.1, c.hom.unop.le hx⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl } := by
    dsimp only [evalHom, P, TopCat.Presheaf.pullback, Functor.lan]
    rw [← Category.assoc, Category.assoc ((L.leftKanExtensionUnit F.presheaf).app c.left),
      L.ι_leftKanExtensionObjIsoColimit_hom F.presheaf (op W) c]
    dsimp only [L]
    exact colimit.ι_desc _ c
  change (((L.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) ≫ evalHom x hx) s = _
  exact ConcreteCategory.congr_hom h1 s

lemma subsingleton_of_eq_bot {W : Opens X} (hW : W = ⊥) :
    Subsingleton (ToType (P.obj (op W))) := by
  have himg : IsOpen (f '' (W : Set XType)) := by rw [hW]; simp
  let e := TopCat.Presheaf.pullbackObjObjOfImageOpen f F.presheaf W himg
  refine ⟨fun a b => ?_⟩
  have h : e.hom a = e.hom b := by
    apply LocallyConstant.ext
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, _⟩ := hy
    rw [hW] at hx
    exact False.elim hx
  have h1 := congrArg e.inv h
  have ha : e.inv (e.hom a) = a := by
    change (e.hom ≫ e.inv) a = a
    rw [e.hom_inv_id]
    rfl
  have hb : e.inv (e.hom b) = b := by
    change (e.hom ≫ e.inv) b = b
    rw [e.hom_inv_id]
    rfl
  rw [ha, hb] at h1
  exact h1

lemma not_isSheaf_P : ¬ P.IsSheaf := by
  intro hP
  let L := (Opens.map f).op
  let cov : Bool → Opens X := fun b => if b then U₁ else U₂
  let topC₁ : CostructuredArrow L (op U₁) :=
    CostructuredArrow.mk (Y := op (⊤ : Opens Y))
      (homOfLE (le_top : U₁ ≤ (Opens.map f).obj ⊤)).op
  let topC₂ : CostructuredArrow L (op U₂) :=
    CostructuredArrow.mk (Y := op (⊤ : Opens Y))
      (homOfLE (le_top : U₂ ≤ (Opens.map f).obj ⊤)).op
  let s₁ : ToType (P.obj (op U₁)) :=
    ((L.leftKanExtensionUnit F.presheaf).app topC₁.left ≫ P.map topC₁.hom)
      (LocallyConstant.const _ (0 : ℤ))
  let s₂ : ToType (P.obj (op U₂)) :=
    ((L.leftKanExtensionUnit F.presheaf).app topC₂.left ≫ P.map topC₂.hom)
      (LocallyConstant.const _ (1 : ℤ))
  let sf : ∀ b : Bool, ToType (P.obj (op (cov b))) := fun b =>
    match b with
    | true => s₁
    | false => s₂
  have hcompat : TopCat.Presheaf.IsCompatible P cov sf := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · exact (subsingleton_of_eq_bot (by dsimp [cov]; rw [inf_comm]; exact U₁_inf_U₂)).elim _ _
    · exact (subsingleton_of_eq_bot (by dsimp [cov]; exact U₁_inf_U₂)).elim _ _
    · rfl
  obtain ⟨s, hs, -⟩ := hP.isSheafUniqueGluing cov sf hcompat
  let U : Opens X := iSup cov
  have hU₁ : U₁ ≤ U := (Opens.leSupr cov true).le
  have hU₂ : U₂ ≤ U := (Opens.leSupr cov false).le
  let isoCol := L.leftKanExtensionObjIsoColimit F.presheaf (op U)
  let hcol_types : IsColimit ((forget AddCommGrpCat.{0}).mapCocone
      (colimit.cocone (CostructuredArrow.proj L (op U) ⋙ F.presheaf))) :=
    isColimitOfPreserves (forget AddCommGrpCat.{0}) (colimit.isColimit _)
  obtain ⟨c, g, hg⟩ := Types.jointly_surjective_of_isColimit hcol_types (isoCol.hom s)
  let g' : LocallyConstant ↥(unop c.left) ℤ := g
  have hs_eq : s = ((L.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) g' := by
    have h1 := congrArg isoCol.inv hg
    have h2 : isoCol.inv (isoCol.hom s) = s := by
      change (isoCol.hom ≫ isoCol.inv) s = s
      rw [isoCol.hom_inv_id]
      rfl
    rw [h2] at h1
    rw [← h1]
    have h3 := L.ι_leftKanExtensionObjIsoColimit_inv F.presheaf (op U) c
    exact ConcreteCategory.congr_hom h3 g'
  have hg_zero : ∀ x (hx : x ∈ U₁), g' ⟨x.1, c.hom.unop.le (hU₁ hx)⟩ = 0 := by
    intro x hx
    have hs1 := hs true
    rw [hs_eq] at hs1
    have hcomp : ((L.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) ≫
        P.map (Opens.leSupr cov true).op =
        (L.leftKanExtensionUnit F.presheaf).app c.left ≫
          P.map (c.hom ≫ (Opens.leSupr cov true).op) := by
      dsimp only [P, TopCat.Presheaf.pullback, Functor.lan]
      rw [Category.assoc, ← Functor.map_comp]
    have hs1' : ((L.leftKanExtensionUnit F.presheaf).app c.left ≫
        P.map (c.hom ≫ (Opens.leSupr cov true).op)) g' = s₁ := by
      rw [← hcomp]
      exact hs1
    have hev := congrArg (evalHom x hx) hs1'
    rw [evalHom_comp_leg x hx topC₁] at hev
    let c' : CostructuredArrow L (op U₁) :=
      CostructuredArrow.mk (c.hom ≫ (Opens.leSupr cov true).op)
    have hev2 := evalHom_comp_leg x hx c' g'
    dsimp [c'] at hev2
    rw [hev2] at hev
    exact hev
  have hg_one : ∀ x (hx : x ∈ U₂), g' ⟨x.1, c.hom.unop.le (hU₂ hx)⟩ = 1 := by
    intro x hx
    have hs2 := hs false
    rw [hs_eq] at hs2
    have hcomp : ((L.leftKanExtensionUnit F.presheaf).app c.left ≫ P.map c.hom) ≫
        P.map (Opens.leSupr cov false).op =
        (L.leftKanExtensionUnit F.presheaf).app c.left ≫
          P.map (c.hom ≫ (Opens.leSupr cov false).op) := by
      dsimp only [P, TopCat.Presheaf.pullback, Functor.lan]
      rw [Category.assoc, ← Functor.map_comp]
    have hs2' : ((L.leftKanExtensionUnit F.presheaf).app c.left ≫
        P.map (c.hom ≫ (Opens.leSupr cov false).op)) g' = s₂ := by
      rw [← hcomp]
      exact hs2
    have hev := congrArg (evalHom x hx) hs2'
    rw [evalHom_comp_leg x hx topC₂] at hev
    let c' : CostructuredArrow L (op U₂) :=
      CostructuredArrow.mk (c.hom ≫ (Opens.leSupr cov false).op)
    have hev2 := evalHom_comp_leg x hx c' g'
    dsimp [c'] at hev2
    rw [hev2] at hev
    exact hev
  let V : Opens Y := c.left.unop
  let V₁ : Set YType := Subtype.val '' {y : (V : Set YType) | g' y = 0}
  let V₂ : Set YType := Subtype.val '' {y : (V : Set YType) | g' y = 1}
  have hV₁ : IsOpen V₁ := V.isOpen.isOpenMap_subtype_val _ (g'.isLocallyConstant.isOpen_fiber 0)
  have hV₂ : IsOpen V₂ := V.isOpen.isOpenMap_subtype_val _ (g'.isLocallyConstant.isOpen_fiber 1)
  have hsub₁ : ∀ x ∈ U₁, x.1 ∈ V₁ := fun x hx =>
    ⟨⟨x.1, c.hom.unop.le (hU₁ hx)⟩, hg_zero x hx, rfl⟩
  have hsub₂ : ∀ x ∈ U₂, x.1 ∈ V₂ := fun x hx =>
    ⟨⟨x.1, c.hom.unop.le (hU₂ hx)⟩, hg_one x hx, rfl⟩
  obtain ⟨y, hy₁, hy₂⟩ := not_disjoint_open_nhds V₁ V₂ hV₁ hV₂ hsub₁ hsub₂
  obtain ⟨⟨y₁, hy₁V⟩, hgy₁, rfl⟩ := hy₁
  obtain ⟨⟨y₂, hy₂V⟩, hgy₂, hy_eq⟩ := hy₂
  have hsub_eq : (⟨y₁, hy₁V⟩ : (V : Set YType)) = ⟨y₂, hy₂V⟩ := Subtype.ext hy_eq.symm
  rw [hsub_eq] at hgy₁
  have : (0 : ℤ) = 1 := hgy₁.symm.trans hgy₂
  exact zero_ne_one this

end OMA.P_mo_73171

theorem OMA.solution : type_of% @OMA.S_mo_73171.main := by
  refine ⟨OMA.P_mo_73171.X, OMA.P_mo_73171.Y, OMA.P_mo_73171.f, OMA.P_mo_73171.F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_iff_compactSpace.mp OMA.P_mo_73171.isClosed_XSet.isCompact
  · exact (inferInstance : CompactSpace OMA.P_mo_73171.YType)
  · exact (inferInstance : T2Space OMA.P_mo_73171.YType)
  · exact (inferInstance : LocallyCompactSpace OMA.P_mo_73171.YType)
  · exact (inferInstance : ParacompactSpace OMA.P_mo_73171.YType)
  · exact OMA.P_mo_73171.isClosed_XSet.isClosedEmbedding_subtypeVal
  · exact OMA.P_mo_73171.not_isSheaf_P
