import OMAStatements.S_mo_218328

open OMA.S_mo_218328 CategoryTheory CategoryTheory.Limits TopCat Topology TopologicalSpace Opposite
open HomologicalComplex

namespace OMA.P_mo_218328

abbrev X := TopCat.of (WithUpper Bool)
abbrev Z := TopCat.of PUnit
abbrev p : X := WithUpper.toUpper false
abbrev q : X := WithUpper.toUpper true
noncomputable def i : Z ⟶ X := TopCat.ofHom (ContinuousMap.const _ p)
abbrev A := AddCommGrpCat.of ℤ

lemma upmem (U : Opens X) (h : p ∈ U) : q ∈ U :=
  IsUpper.isUpperSet_of_isOpen U.2 (by decide : p ≤ q) h

noncomputable def S (x : X) : X.Sheaf AddCommGrpCat := by
  classical exact skyscraperSheaf x A

lemma eqobj (U : (Opens X)ᵒᵖ) (x : X) (h : x ∈ U.unop) :
    (S x).obj.obj U = A := by
  classical
  simp [S, h]

lemma zz (U : (Opens X)ᵒᵖ) (x : X) (h : x ∉ U.unop) :
    IsZero ((S x).obj.obj U) := by
  classical
  exact (isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := A) h).isZero

noncomputable def d : S q ⟶ S p := by
  classical
  refine ⟨{ app := fun U => if h : p ∈ U.unop then
              eqToHom ((eqobj U q (upmem _ h)).trans (eqobj U p h).symm) else 0
            naturality := ?_ }⟩
  intro U V f
  by_cases h : p ∈ V.unop
  · have hU := f.unop.le h
    have hq := upmem _ h
    have hqU := upmem _ hU
    simp [S, h, hU, hq, hqU]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  · exact (zz V p h).eq_of_tgt _ _

lemma dIso (U : (Opens X)ᵒᵖ) (h : p ∈ U.unop) :
    IsIso (d.hom.app U) := by
  classical
  simp [d, h]
  infer_instance

noncomputable def W : Opens X := ⟨(Set.Iic p)ᶜ, isClosed_Iic.isOpen_compl⟩

lemma revzero (g : S p ⟶ S q) : g = 0 := by
  classical
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change g.hom.app U = 0
  by_cases h : p ∈ U.unop
  · have hW : W ≤ U.unop := by
      intro x hx
      have : x = q := by
        change Bool at x
        change ¬ x ≤ false at hx
        change x = true
        cases x
        · exact (hx (by decide)).elim
        · rfl
      rw [this]
      exact upmem _ h
    have hz : IsZero ((S p).obj.obj (op W)) := zz _ _ (by simp [W])
    have hq : q ∈ W := by
      change ¬ (true : Bool) ≤ false
      decide
    let f : U ⟶ op W := (homOfLE hW).op
    have he : (S q).obj.obj U = (S q).obj.obj (op W) :=
      (eqobj U q (upmem _ h)).trans (eqobj (op W) q hq).symm
    have hmEq : (S q).obj.map f = eqToHom he := by simp [S, hq]; rfl
    have hm : IsIso ((S q).obj.map f) := by
      rw [hmEq]
      infer_instance
    have hn := g.hom.naturality f
    rw [hz.eq_of_tgt ((S p).obj.map f) 0, zero_comp] at hn
    exact (cancel_mono ((S q).obj.map f)).1 (by simpa using hn.symm)
  · exact (zz U p h).eq_of_src _ _

noncomputable abbrev L := TopCat.Sheaf.pullback AddCommGrpCat i
noncomputable abbrev R := TopCat.Sheaf.pushforward AddCommGrpCat i

lemma rz (K : Z.Sheaf AddCommGrpCat) (U : (Opens X)ᵒᵖ) (h : p ∉ U.unop) :
    IsZero ((R.obj K).obj.obj U) := by
  apply IsTerminal.isZero
  apply K.isTerminalOfEqEmpty
  ext x
  cases x
  change p ∈ U.unop ↔ False
  exact iff_false_intro h

lemma bij (K : Z.Sheaf AddCommGrpCat) :
    Function.Bijective (fun (g : S p ⟶ R.obj K) => d ≫ g) := by
  classical
  constructor
  · intro f g e
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    by_cases h : p ∈ U.unop
    · letI := dIso U h
      exact (cancel_epi (d.hom.app U)).1 (congrArg (fun k => k.hom.app U) e)
    · exact (rz K U h).eq_of_tgt _ _
  · intro g
    let f : S p ⟶ R.obj K := ⟨{
      app := fun U => if h : p ∈ U.unop then
        (letI := dIso U h; inv (d.hom.app U)) ≫ g.hom.app U else 0
      naturality := by
        intro U V a
        by_cases h : p ∈ V.unop
        · have hu := a.unop.le h
          letI := dIso U hu
          letI := dIso V h
          simp only [dif_pos h, dif_pos hu]
          apply (cancel_epi (d.hom.app U)).1
          rw [← Category.assoc, ← d.hom.naturality, Category.assoc, IsIso.hom_inv_id_assoc]
          simp only [Category.assoc, IsIso.hom_inv_id_assoc]
          exact g.hom.naturality a
        · exact (rz K V h).eq_of_tgt _ _ }⟩
    refine ⟨f, ?_⟩
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    by_cases h : p ∈ U.unop
    · letI := dIso U h
      change d.hom.app U ≫ f.hom.app U = _
      simp [f, h]
    · exact (rz K U h).eq_of_tgt _ _

lemma pullIso : IsIso (L.map d) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat i
  apply isIso_of_coyoneda_map_bijective
  intro K
  have h := ((adj.homEquiv (S q) K).symm.bijective.comp
    ((bij K).comp (adj.homEquiv (S p) K).bijective))
  convert h using 1
  ext g
  simpa [Function.comp_def] using (adj.homEquiv_naturality_left_symm d ((adj.homEquiv (S p) K) g)).symm

lemma nonz : ¬ IsZero (L.obj (S q)) := by
  classical
  intro h
  have e : S p = R.obj (skyscraperSheaf (X := Z) PUnit.unit A) := by
    apply ObjectProperty.FullSubcategory.ext
    exact skyscraperPresheaf_eq_pushforward p A
  have hd : d ≠ 0 := by
    intro hd
    let U : (Opens X)ᵒᵖ := op ⊤
    have hp : p ∈ U.unop := by trivial
    have hq : q ∈ U.unop := by trivial
    have hh := congrArg (fun k : S q ⟶ S p => k.hom.app U) hd
    have hz : IsZero ((S q).obj.obj U) := by
      letI := dIso U hp
      exact IsZero.of_mono_eq_zero (d.hom.app U) hh
    have ha : IsZero A := hz.of_iso (eqToIso (eqobj U q hq)).symm
    have := congrArg (fun f : A ⟶ A => f (1 : ℤ)) ((IsZero.iff_id_eq_zero A).mp ha)
    exact one_ne_zero this
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat i
  let K := skyscraperSheaf (X := Z) PUnit.unit A
  have hh : d ≫ eqToHom e = (0 : S q ⟶ R.obj K) :=
    (adj.homEquiv _ _).symm.injective (h.eq_of_src _ _)
  exact hd ((cancel_mono (eqToHom e)).1 (by simpa using hh))

end OMA.P_mo_218328

open OMA.P_mo_218328

theorem OMA.solution : type_of% @OMA.S_mo_218328.main := by
  classical
  let F := double d (by decide : (ComplexShape.up ℤ).Rel 0 1)
  let K := (restrict i).obj F
  have h0 := doubleXIso₀ d (by decide : (ComplexShape.up ℤ).Rel 0 1)
  have h1 := doubleXIso₁ d (by decide : (ComplexShape.up ℤ).Rel 0 1) (by decide)
  have hk0 : K.X 0 ≅ L.obj (S q) := L.mapIso h0
  have hk1 : K.X 1 ≅ L.obj (S p) := L.mapIso h1
  have htw : TwoTerm F := fun k a b => isZero_double_X d _ k a b
  have kz : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → IsZero (K.X k) :=
    fun k a b => L.map_isZero (htw k a b)
  have hd : IsIso (K.d 0 1) := by
    letI := pullIso
    change IsIso (L.map (F.d 0 1))
    rw [double_d _ _ (by decide)]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  letI := hd
  refine ⟨X, Z, i, F, HomologicalComplex.zero, ?_, htw, fun _ _ _ => Limits.isZero_zero _, ?_, ?_⟩
  · refine ⟨IsEmbedding.of_subsingleton _, ?_⟩
    convert (isClosed_Iic : IsClosed (Set.Iic p)) using 1
    ext x
    change Bool at x
    change x ∈ Set.range (fun _ : PUnit => (false : Bool)) ↔ x ∈ Set.Iic false
    cases x <;> decide
  · let t : ∀ a b : ℤ, K.X a ⟶ K.X b := fun a b =>
      if ha : a = 1 then if hb : b = 0 then eqToHom (congrArg K.X ha) ≫ (-inv (K.d 0 1)) ≫
        eqToHom (congrArg K.X hb.symm) else 0 else 0
    refine ⟨⟨0, 0, ⟨t, ?_, ?_⟩, Homotopy.ofEq (HomologicalComplex.isZero_zero.eq_of_src _ _)⟩⟩
    · intro a b h
      by_cases ha : a = 1 <;> by_cases hb : b = 0
      · subst a; subst b; exact (h (by decide)).elim
      all_goals simp [t, *]
    · intro a
      by_cases ha : a = 0
      · subst a
        rw [dNext_eq t (by decide : (ComplexShape.up ℤ).Rel 0 1),
          prevD_eq t (by decide : (ComplexShape.up ℤ).Rel (-1) 0)]
        simp [t]
        change 0 = -𝟙 (K.X 0) + 𝟙 (K.X 0)
        simp
      by_cases hb : a = 1
      · subst a
        rw [dNext_eq t (by decide : (ComplexShape.up ℤ).Rel 1 2),
          prevD_eq t (by decide : (ComplexShape.up ℤ).Rel 0 1)]
        simp [t]
        change 0 = -𝟙 (K.X 1) + 𝟙 (K.X 1)
        simp
      exact (kz a ha hb).eq_of_src _ _
  · rintro ⟨H, ⟨e⟩, h⟩
    have hz : IsZero (L.obj (H.X 0)) := (Limits.isZero_zero _).of_iso (h 0).some
    let t := e.homotopyHomInvId
    have ht : t.hom 1 0 = 0 := by
      have hh := revzero (h1.inv ≫ t.hom 1 0 ≫ h0.hom)
      simpa using congrArg (fun f => h1.hom ≫ f ≫ h0.inv) hh
    have hc := t.comm 0
    have hp : F.d (-1) 0 = 0 := (htw (-1) (by decide) (by decide)).eq_of_src _ _
    rw [dNext_eq _ (by decide : (ComplexShape.up ℤ).Rel 0 1),
      prevD_eq _ (by decide : (ComplexShape.up ℤ).Rel (-1) 0)] at hc
    simp only [ht, hp, comp_zero, zero_add, comp_f, id_f] at hc
    have hh := congrArg L.map hc
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hz.eq_of_tgt (L.map (e.hom.f 0)) 0, zero_comp] at hh
    exact nonz (((IsZero.iff_id_eq_zero _).2 hh.symm).of_iso hk0.symm)
