import OMAStatements.S_mo_455285

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject
open OMA.S_mo_455285

universe u v
namespace Aux455
variable (k : Type u) [Field k]
abbrev IV := Ind (ModuleCat.{u} k)ᵒᵖ
abbrev C := (ModuleCat.{u} k)ᵒᵖ
abbrev Ix := ULift.{v} ℕ

noncomputable instance : HasZeroObject (IV k) := by
  let Y : C k ⥤ IV k := Ind.yoneda
  let Z : C k := op (0 : ModuleCat.{u} k)
  have z : IsZero Z := (isZero_zero _).op
  let i := IsInitial.isInitialObj Y Z z.isInitial
  let t := IsTerminal.isTerminalObj Y Z z.isTerminal
  exact (IsZero.mk (fun X => ⟨⟨⟨i.to X⟩, fun f => i.hom_ext f _⟩⟩)
    (fun X => ⟨⟨⟨t.from X⟩, fun f => t.hom_ext f _⟩⟩)).hasZeroObject

noncomputable instance : HasZeroMorphisms (IV k) := HasZeroObject.zeroMorphismsOfZeroObject
noncomputable instance : HasCoproducts.{u} (IV k) := hasCoproducts_of_finite_and_filtered

lemma probes (X Y : IV k) (f g : X ⟶ Y)
    (h : ∀ (A : C k) (a : Ind.yoneda.obj A ⟶ X), a ≫ f = a ≫ g) : f = g := by
  let e := X.colimitPresentationCompYoneda
  apply (cancel_epi e.hom).1
  apply colimit.hom_ext
  intro j
  simpa only [Category.assoc] using h (X.presentation.F.obj j)
    (colimit.ι (X.presentation.F ⋙ Ind.yoneda) j ≫ e.hom)

lemma probeFactor {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ IV k}
    {c : Cocone F} (hc : IsColimit c) (A : C k) (f : Ind.yoneda.obj A ⟶ c.pt) :
    ∃ j, ∃ g : Ind.yoneda.obj A ⟶ F.obj j, g ≫ c.ι.app j = f := by
  let U := Ind.inclusion (C k)
  let E := (evaluation (C k)ᵒᵖ (Type u)).obj (op A)
  let e := Ind.yonedaCompInclusion (C := C k)
  let x := yonedaEquiv (e.inv.app A ≫ U.map f)
  obtain ⟨j,y,hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (U ⋙ E) hc) x
  let g := U.preimage (e.hom.app A ≫ yonedaEquiv.symm y)
  refine ⟨j, g, U.map_injective ?_⟩
  rw [U.map_comp, Functor.map_preimage]
  apply (cancel_epi (e.inv.app A)).1
  apply yonedaEquiv.injective
  rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change ConcreteCategory.hom ((U.map (c.ι.app j)).app (op A)) y = x at hy
  simpa only [x, yonedaEquiv_comp, Equiv.apply_symm_apply] using hy

noncomputable abbrev K : IV k := Ind.yoneda.obj (op (ModuleCat.of k k))
noncomputable abbrev fam : Ix.{u} → IV k := fun _ => K k
noncomputable abbrev S : IV k := ∐ fam k

noncomputable def shift (n : ℕ) : S k ⟶ S k :=
  Sigma.desc fun i : Ix.{u} => Sigma.ι (fam k) ⟨i.down + n⟩

@[simp] lemma shift_ι (n : ℕ) (i : Ix.{u}) :
    Sigma.ι (fam k) i ≫ shift k n = Sigma.ι (fam k) ⟨i.down + n⟩ := by simp [shift]

noncomputable def tower : (Ix.{v})ᵒᵖ ⥤ IV k where
  obj _ := S k
  map {i j} _ := shift k (i.unop.down - j.unop.down)
  map_id i := by
    apply Sigma.hom_ext
    intro j
    simp
  map_comp {i j l} f g := by
    have hf := leOfHom f.unop
    have hg := leOfHom g.unop
    change j.unop.down ≤ i.unop.down at hf
    change l.unop.down ≤ j.unop.down at hg
    change shift k (i.unop.down - l.unop.down) =
      shift k (i.unop.down - j.unop.down) ≫ shift k (j.unop.down - l.unop.down)
    apply Sigma.hom_ext
    intro a
    rw [← Category.assoc, shift_ι, shift_ι, shift_ι]
    congr 2
    dsimp only
    omega

noncomputable def fold : S k ⟶ K k := Sigma.desc fun _ => 𝟙 _
@[simp] lemma fold_ι (i : Ix.{u}) : Sigma.ι (fam k) i ≫ fold k = 𝟙 (K k) := by simp [fold]

noncomputable def foldNT : tower.{u,v} k ⟶ (Functor.const (Ix.{v})ᵒᵖ).obj (K k) where
  app _ := fold k
  naturality := by
    intro i j f
    change shift k (i.unop.down - j.unop.down) ≫ fold k = fold k ≫ 𝟙 _
    rw [Category.comp_id]
    apply Sigma.hom_ext
    intro a
    rw [← Category.assoc, shift_ι, fold_ι, fold_ι]

lemma foldSplit (j : (Ix.{v})ᵒᵖ) : ∃ r, r ≫ (foldNT k).app j = 𝟙 _ :=
  ⟨Sigma.ι (fam k) ⟨0⟩, fold_ι k ⟨0⟩⟩

noncomputable def zeroCone : Cone (tower.{u,v} k) where
  pt := 0
  π := { app := fun _ => 0, naturality := by intros; simp }

noncomputable abbrev subFam (s : Finset (Discrete Ix.{u})) : s → IV k := fun _ => K k
noncomputable def cut (s : Finset (Discrete Ix.{u})) : S k ⟶ ∐ subFam k s :=
  Sigma.desc fun (i : Ix.{u}) => @dite _ (Discrete.mk i ∈ s) (Classical.propDecidable _) (fun h =>
    Sigma.ι (subFam k s) ⟨Discrete.mk i, h⟩) (fun _ => 0)

lemma cut_eq (s : Finset (Discrete Ix.{u})) (i : Ix.{u}) (h : Discrete.mk i ∉ s) :
    Sigma.ι (fam k) i ≫ cut k s = 0 := by rw [cut, Sigma.ι_desc, dif_neg h]

lemma cut_retract (s : Finset (Discrete Ix.{u})) :
    (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone (fam k)).ι.app s ≫ cut k s = 𝟙 _ := by
  classical
  change (Sigma.desc (fun a : s => Sigma.ι (fam k) a.val.as) : (∐ subFam k s) ⟶ S k) ≫ cut k s = 𝟙 _
  apply Sigma.hom_ext
  intro a
  rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc, cut, Sigma.ι_desc]
  exact dif_pos a.property

lemma shift_cut (s : Finset (Discrete Ix.{u})) :
    shift k (s.sup (fun i => i.as.down) + 1) ≫ cut k s = 0 := by
  classical
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, shift_ι, comp_zero]
  apply cut_eq
  intro hm
  have h := Finset.le_sup (f := fun i : Discrete Ix.{u} => i.as.down) hm
  change i.down + (s.sup (fun i => i.as.down) + 1) ≤ _ at h
  omega

noncomputable def zeroLimit : IsLimit (zeroCone.{u,v} k) := by
  refine { lift := fun _ => 0, fac := ?_, uniq := ?_ }
  · intro c j
    let p (i : (Ix.{v})ᵒᵖ) : c.pt ⟶ S k := c.π.app i
    change (0 : c.pt ⟶ (0 : IV k)) ≫ (0 : (0 : IV k) ⟶ S k) = p j
    rw [zero_comp]
    symm
    apply probes k
    intro A a
    change a ≫ p j = a ≫ (0 : c.pt ⟶ S k)
    rw [comp_zero]
    obtain ⟨s, b, hb⟩ := probeFactor k
      (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone (fam k)) A (a ≫ p j)
    change Ind.yoneda.obj A ⟶ (∐ subFam k s) at b
    let ins : (∐ subFam k s) ⟶ S k :=
      (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone (fam k)).ι.app s
    change b ≫ ins = a ≫ p j at hb
    have hi : ins ≫ cut k s = 𝟙 _ := cut_retract k s
    let d := s.sup (fun i => i.as.down) + 1
    let j' : Ix.{v} := ⟨j.unop.down + d⟩
    let f : op j' ⟶ j := (homOfLE (show j.unop ≤ j' from Nat.le_add_right _ _)).op
    have hh := c.w f
    change p (op j') ≫ shift k (j'.down - j.unop.down) = p j at hh
    have hd : j'.down - j.unop.down = d := by simp [j']
    rw [hd] at hh
    have hh' : (a ≫ p j) ≫ cut k s = 0 := by
      rw [← hh, Category.assoc a, Category.assoc (p (op j')), shift_cut, comp_zero, comp_zero]
    have hb' := congrArg (fun g => g ≫ cut k s) hb
    rw [Category.assoc, hi, Category.comp_id, hh'] at hb'
    rw [← hb, hb', zero_comp]
  · intro s m _
    exact (isZero_zero _).eq_of_tgt _ _

lemma typeInj {J : Type*} [Category J] [IsFiltered J] {F G : J ⥤ Type v} (α : F ⟶ G)
    {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d)
    (m : c.pt ⟶ d.pt) (hm : ∀ j, c.ι.app j ≫ m = α.app j ≫ d.ι.app j)
    (hi : ∀ j, Function.Injective (fun x => α.app j x)) :
    Function.Injective (fun x => m x) := by
  intro a b hab
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hc a
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc b
  have w : (d.ι.app i) (α.app i x) = (d.ι.app j) (α.app j y) := by
    calc
      _ = m a := by rw [← hx]; exact (congrArg (fun f => f x) (hm i)).symm
      _ = m b := hab
      _ = _ := by rw [← hy]; exact congrArg (fun f => f y) (hm j)
  obtain ⟨l,f,g,h⟩ := (Types.FilteredColimit.isColimit_eq_iff G hd).1 w
  have h' : F.map f x = F.map g y := hi l <| calc
    _ = G.map f (α.app i x) := congrArg (fun f => f x) (α.naturality f)
    _ = G.map g (α.app j y) := h
    _ = _ := (congrArg (fun f => f y) (α.naturality g)).symm
  rw [← hx, ← hy]
  exact (Types.FilteredColimit.isColimit_eq_iff F hc).2 ⟨l,f,g,h'⟩

lemma indMono {A : Type*} [Category.{v} A] {J : Type v} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ Ind A} (α : F ⟶ G) {c : Cocone F} {d : Cocone G}
    (hc : IsColimit c) (hd : IsColimit d) (m : c.pt ⟶ d.pt)
    (hm : ∀ j, c.ι.app j ≫ m = α.app j ≫ d.ι.app j)
    (hs : ∀ j, ∃ r, α.app j ≫ r = 𝟙 _) : Mono m := by
  let U := Ind.inclusion A
  constructor
  intro Z f g h
  apply U.map_injective
  ext X x
  let E := U ⋙ (evaluation Aᵒᵖ (Type v)).obj X
  have hi := typeInj (Functor.whiskerRight α E) (isColimitOfPreserves E hc)
    (isColimitOfPreserves E hd) (E.map m)
    (fun j => by
      change E.map (c.ι.app j) ≫ E.map m = E.map (α.app j) ≫ E.map (d.ι.app j)
      rw [← E.map_comp, ← E.map_comp, hm])
    (fun j => by
      obtain ⟨r, hr⟩ := hs j
      have h' : E.map (α.app j) ≫ E.map r = 𝟙 _ := by rw [← E.map_comp, hr, E.map_id]
      exact fun x y e => by
        have hx := congrArg (fun f => f x) h'
        have hy := congrArg (fun f => f y) h'
        exact hx.symm.trans ((congrArg (fun z => E.map r z) e).trans hy))
  exact hi (congrArg (fun l => l x) (show E.map f ≫ E.map m = E.map g ≫ E.map m by
    rw [← E.map_comp, ← E.map_comp, h]))

lemma nonzeroK {z : IV k} (hz : IsZero z) (m : z ⟶ K k) : ¬ Epi m := by
  intro hm
  let A := ModuleCat.of k k
  let Y : C k ⥤ IV k := Ind.yoneda
  have h : Y.map ((𝟙 A).op) = Y.map ((0 : A ⟶ A).op) := by
    change Y.map (𝟙 (op A)) = _
    rw [Y.map_id]
    exact (cancel_epi m).1 (hz.eq_of_src _ _)
  have hh := Quiver.Hom.op_inj (Y.map_injective h)
  have h1 := congrArg (fun f : A ⟶ A => f.hom (1 : k)) hh
  exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [A] using h1)

lemma noDual {D : (Ix.{u})ᵒᵖ ⥤ IV k} (c : Cone D) (hc : IsLimit c) (hz : IsZero c.pt)
    (α : D ⟶ (Functor.const (Ix.{u})ᵒᵖ).obj (K k))
    (hs : ∀ j, ∃ r, r ≫ α.app j = 𝟙 _) : ¬ Nonempty (ProVec k ≌ (ProVec k)ᵒᵖ) := by
  rintro ⟨e⟩
  let E : ProVec k ⥤ IV k := (e.trans (opOpEquivalence (IV k))).functor
  let G := (Functor.const (Ix.{u})ᵒᵖ).obj (K k)
  let d : Cone G := { pt := K k, π := 𝟙 _ }
  have hd : IsLimit d := by
    refine { lift := fun s => s.π.app (op ⟨0⟩), fac := ?_, uniq := ?_ }
    · intro s j
      change s.π.app (op ⟨0⟩) ≫ 𝟙 (K k) = s.π.app j
      let f : j ⟶ op (⟨0⟩ : Ix.{u}) := (homOfLE (show (⟨0⟩ : Ix.{u}) ≤ j.unop from Nat.zero_le _)).op
      have h := s.w f
      change s.π.app j ≫ 𝟙 (K k) = s.π.app (op ⟨0⟩) at h
      erw [Category.comp_id] at h
      erw [Category.comp_id]
      exact h.symm
    · intro s m hm
      have h := hm (op ⟨0⟩)
      change m ≫ 𝟙 (K k) = _ at h
      erw [Category.comp_id] at h
      exact h
  let m : c.pt ⟶ K k := c.π.app (op ⟨0⟩) ≫ α.app (op ⟨0⟩)
  have hm (j : (Ix.{u})ᵒᵖ) : m = c.π.app j ≫ α.app j := by
    let f : j ⟶ op (⟨0⟩ : Ix.{u}) := (homOfLE (show (⟨0⟩ : Ix.{u}) ≤ j.unop from Nat.zero_le _)).op
    have h := α.naturality f
    change D.map f ≫ α.app (op ⟨0⟩) = α.app j ≫ 𝟙 _ at h
    dsimp only [m]
    rw [← c.w f, Category.assoc, h, Category.comp_id]
  let d' : Cocone G.rightOp := coconeRightOpOfCone d
  let c' : Cocone D.rightOp := coconeRightOpOfCone c
  have hd' : IsColimit d' := isColimitCoconeRightOpOfCone G hd
  have hc' : IsColimit c' := isColimitCoconeRightOpOfCone D hc
  have hmono : Mono (E.map m.op) := indMono (Functor.whiskerRight α.rightOp E)
    (c := E.mapCocone d') (d := E.mapCocone c')
    (isColimitOfPreserves E hd') (isColimitOfPreserves E hc') (E.map m.op)
    (fun j => by
      change E.map (𝟙 _).op ≫ E.map m.op = E.map (α.app (op j)).op ≫ E.map (c.π.app (op j)).op
      rw [← E.map_comp, ← E.map_comp]
      apply congrArg E.map
      apply Quiver.Hom.unop_inj
      change m ≫ 𝟙 (K k) = _
      erw [Category.comp_id]
      exact hm (op j))
    (fun j => by
      obtain ⟨r, hr⟩ := hs (op j)
      refine ⟨E.map r.op, ?_⟩
      change E.map (α.app (op j)).op ≫ E.map r.op = 𝟙 _
      rw [← E.map_comp, ← E.map_id]
      exact congrArg E.map (Quiver.Hom.unop_inj hr))
  apply nonzeroK k hz m
  constructor
  intro Z f g h
  apply Quiver.Hom.op_inj
  apply E.map_injective
  apply (cancel_mono (E.map m.op)).1
  rw [← E.map_comp, ← E.map_comp]
  exact congrArg (fun t => E.map t.op) h

lemma prof : IsProfinite k (op (K k)) := by
  let F : PUnit.{u+1} ⥤ FGModuleCat.{u} k := (Functor.const _).obj (FGModuleCat.of k k)
  let c : Cone (F ⋙ finiteVecInclusion k ⋙ constantVec k) :=
    { pt := op (K k)
      π := { app := fun _ => 𝟙 _, naturality := by intros; simp [F]; rfl } }
  refine ⟨PUnit.{u+1}, inferInstance, inferInstance, F, c, ⟨?_⟩, ⟨Iso.refl _⟩⟩
  refine { lift := fun s => s.π.app PUnit.unit, fac := ?_, uniq := ?_ }
  · intro s j
    cases j
    exact Category.comp_id _
  · intro s m h
    have hh := h PUnit.unit
    change m ≫ 𝟙 _ = _ at hh
    simpa only [Category.comp_id] using hh

lemma compactContra {D : (Ix.{v})ᵒᵖ ⥤ IV k} (c : Cone D) (hc : IsLimit c) (hz : IsZero c.pt)
    (α : D ⟶ (Functor.const (Ix.{v})ᵒᵖ).obj (K k))
    (hs : ∀ j, ∃ r, r ≫ α.app j = 𝟙 _) : ¬ IsFinitelyPresentable.{v} (op (K k)) := by
  intro hf
  let cc : Cocone D.rightOp := coconeRightOpOfCone c
  have hcc : IsColimit cc := isColimitCoconeRightOpOfCone D hc
  have : PreservesFilteredColimitsOfSize.{v,v} (coyoneda.obj (op (op (K k)))) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp hf
  let j : Ix.{v} := ⟨0⟩
  let a : op (K k) ⟶ D.rightOp.obj j := (α.app (op j)).op
  let b : op (K k) ⟶ D.rightOp.obj j := (0 : D.obj (op j) ⟶ K k).op
  have h : a ≫ cc.ι.app j = b ≫ cc.ι.app j := by
    apply Quiver.Hom.unop_inj
    exact hz.eq_of_src _ _
  obtain ⟨l, f, he⟩ := exists_eq_of_preservesColimit_coyoneda_self hcc a b h
  have h₁ : D.map f.op ≫ α.app (op j) = 0 := by
    have h₂ := congrArg Quiver.Hom.unop he
    change D.map f.op ≫ α.app (op j) = D.map f.op ≫ 0 at h₂
    simpa using h₂
  have h₂ := α.naturality f.op
  change D.map f.op ≫ α.app (op j) = α.app (op l) ≫ 𝟙 _ at h₂
  rw [Category.comp_id, h₁] at h₂
  obtain ⟨r,hr⟩ := hs (op l)
  change K k ⟶ D.obj (op l) at r
  change r ≫ α.app (op l) = 𝟙 (K k) at hr
  have hh : 𝟙 (K k) = 0 := by rw [← hr, ← h₂, comp_zero]
  exact nonzeroK k hz (hz.to_ (K k)) ⟨fun g h _ => by rw [← Category.id_comp g, ← Category.id_comp h, hh, zero_comp, zero_comp]⟩
end Aux455

open Aux455

theorem OMA.solution : type_of% @OMA.S_mo_455285.main := by
  intro k hk
  have h := noDual k (zeroCone k) (zeroLimit k) (isZero_zero _) (foldNT k) (foldSplit k)
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨D, _, hD⟩
    have := hD
    exact h ⟨D.asEquivalence⟩
  · intro _ hall
    exact compactContra k (zeroCone k) (zeroLimit k) (isZero_zero _) (foldNT k) (foldSplit k)
      (hall (op (K k)) (prof k))
