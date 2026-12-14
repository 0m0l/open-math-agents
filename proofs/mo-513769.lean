import OMAStatements.S_mo_513769

open CategoryTheory OMA.S_mo_513769

namespace OMA.Mo513769Proof

private def discreteBoolSketch : CatPo where
  obj := Discrete Bool
  instCategory := inferInstance
  J := {s | ∃ b : Discrete Bool, s = S_mo_513769.Square.id b}
  all_isPushout := by
    rintro s ⟨b, rfl⟩
    exact IsPushout.id_horiz (𝟙 b)
  id_mem := fun b => ⟨b, rfl⟩

private def inlSketch : terminalSketch ⟶ discreteBoolSketch where
  functor :=
    { obj := fun _ => ⟨false⟩
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map_mem := by
    rintro s rfl
    exact ⟨⟨false⟩, rfl⟩

private def inrSketch : terminalSketch ⟶ discreteBoolSketch where
  functor :=
    { obj := fun _ => ⟨true⟩
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map_mem := by
    rintro s rfl
    exact ⟨⟨true⟩, rfl⟩

private def copairBool {Y : CatPo} (f g : terminalSketch ⟶ Y) : discreteBoolSketch ⟶ Y where
  functor :=
    { obj := fun b => if b.as then g.functor.obj ⟨PUnit.unit⟩ else f.functor.obj ⟨PUnit.unit⟩
      map := fun {a b} u =>
        eqToHom (congrArg
          (fun x : Bool =>
            if x then g.functor.obj ⟨PUnit.unit⟩ else f.functor.obj ⟨PUnit.unit⟩)
          (Discrete.eq_of_hom (show (⟨a.as⟩ : Discrete Bool) ⟶ ⟨b.as⟩ from u)))
      map_id := fun _ => rfl
      map_comp := fun _ _ => by simp }
  map_mem := by
    rintro s ⟨b, rfl⟩
    exact Y.id_mem _

private lemma catPoHom_ext {A B : CatPo} {f g : CatPo.Hom A B} (h : f.functor = g.functor) :
    f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private lemma discretePUnit_hom_eq_id (u : (⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ⟨PUnit.unit⟩) :
    u = 𝟙 _ := by
  rcases u with ⟨⟨_⟩⟩
  rfl

private lemma inl_copairBool {Y : CatPo} (f g : terminalSketch ⟶ Y) :
    inlSketch ≫ copairBool f g = f := by
  apply catPoHom_ext
  refine CategoryTheory.Functor.ext (h_obj := fun ⟨⟨⟩⟩ => rfl) fun a b u => ?_
  rcases a with ⟨⟨⟩⟩
  rcases b with ⟨⟨⟩⟩
  rw [discretePUnit_hom_eq_id u]
  change (copairBool f g).functor.map (𝟙 ⟨false⟩) =
    𝟙 _ ≫ f.functor.map (𝟙 ⟨PUnit.unit⟩) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (f.functor.map_id ⟨PUnit.unit⟩).symm

private lemma inr_copairBool {Y : CatPo} (f g : terminalSketch ⟶ Y) :
    inrSketch ≫ copairBool f g = g := by
  apply catPoHom_ext
  refine CategoryTheory.Functor.ext (h_obj := fun ⟨⟨⟩⟩ => rfl) fun a b u => ?_
  rcases a with ⟨⟨⟩⟩
  rcases b with ⟨⟨⟩⟩
  rw [discretePUnit_hom_eq_id u]
  change (copairBool f g).functor.map (𝟙 ⟨true⟩) =
    𝟙 _ ≫ g.functor.map (𝟙 ⟨PUnit.unit⟩) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (g.functor.map_id ⟨PUnit.unit⟩).symm

private abbrev W : Type := WreathObj (Discrete PUnit.{1})

private def wZero : W := ⟨0, Fin.elim0⟩

private def wOne : W := ⟨1, fun _ => ⟨PUnit.unit⟩⟩

private noncomputable def prodLeftFunctor : W ⥤ W × W where
  obj x := (x, wZero)
  map f := (f, 𝟙 wZero)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (Category.comp_id _).symm

private noncomputable def prodRightFunctor : W ⥤ W × W where
  obj x := (wZero, x)
  map f := (𝟙 wZero, f)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Category.comp_id _).symm rfl

private lemma isPushout_prod {C D : Type*} [Category C] [Category D]
    {z₁ x₁ y₁ p₁ : C} {t₁ : z₁ ⟶ x₁} {l₁ : z₁ ⟶ y₁} {r₁ : x₁ ⟶ p₁} {b₁ : y₁ ⟶ p₁}
    {z₂ x₂ y₂ p₂ : D} {t₂ : z₂ ⟶ x₂} {l₂ : z₂ ⟶ y₂} {r₂ : x₂ ⟶ p₂} {b₂ : y₂ ⟶ p₂}
    (h₁ : IsPushout t₁ l₁ r₁ b₁) (h₂ : IsPushout t₂ l₂ r₂ b₂) :
    IsPushout (P := (p₁, p₂)) (Z := (z₁, z₂)) (X := (x₁, x₂)) (Y := (y₁, y₂))
      (t₁, t₂) (l₁, l₂) (r₁, r₂) (b₁, b₂) := by
  let ft : (z₁, z₂) ⟶ (x₁, x₂) := (t₁, t₂)
  let fl : (z₁, z₂) ⟶ (y₁, y₂) := (l₁, l₂)
  let fr : (x₁, x₂) ⟶ (p₁, p₂) := (r₁, r₂)
  let fb : (y₁, y₂) ⟶ (p₁, p₂) := (b₁, b₂)
  have hcomm : ft ≫ fr = fl ≫ fb := Prod.ext h₁.w h₂.w
  refine IsPushout.of_isColimit (c := Limits.PushoutCocone.mk fr fb hcomm) ?_
  refine Limits.PushoutCocone.IsColimit.mk hcomm
    (fun s => (h₁.desc s.inl.1 s.inr.1 (congrArg Prod.fst s.condition),
      h₂.desc s.inl.2 s.inr.2 (congrArg Prod.snd s.condition)))
    (fun s => Prod.ext (h₁.inl_desc _ _ _) (h₂.inl_desc _ _ _))
    (fun s => Prod.ext (h₁.inr_desc _ _ _) (h₂.inr_desc _ _ _))
    (fun s m hml hmr => Prod.ext
      (h₁.hom_ext
        (by rw [IsPushout.inl_desc]; exact congrArg Prod.fst hml)
        (by rw [IsPushout.inr_desc]; exact congrArg Prod.fst hmr))
      (h₂.hom_ext
        (by rw [IsPushout.inl_desc]; exact congrArg Prod.snd hml)
        (by rw [IsPushout.inr_desc]; exact congrArg Prod.snd hmr)))

private noncomputable def counterSketch : CatPo where
  obj := W × W
  instCategory := inferInstance
  J := {q | (∃ s ∈ (deltaWreathSketch terminalSketch).J, q = s.map prodLeftFunctor) ∨
    (∃ s ∈ (deltaWreathSketch terminalSketch).J, q = s.map prodRightFunctor) ∨
    (∃ p : W × W, q = S_mo_513769.Square.id p)}
  all_isPushout := by
    rintro q (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨p, rfl⟩)
    · exact isPushout_prod ((deltaWreathSketch terminalSketch).all_isPushout s hs)
        (IsPushout.id_horiz (𝟙 wZero))
    · exact isPushout_prod (IsPushout.id_horiz (𝟙 wZero))
        ((deltaWreathSketch terminalSketch).all_isPushout s hs)
    · exact IsPushout.id_horiz (𝟙 p)
  id_mem := fun p => Or.inr (Or.inr ⟨p, rfl⟩)

private noncomputable def counterPoint : terminalSketch ⟶ counterSketch where
  functor :=
    { obj := fun _ => (wZero, wZero)
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map_mem := by
    rintro s rfl
    exact Or.inr (Or.inr ⟨(wZero, wZero), rfl⟩)

private noncomputable def counterD : CatPoPointed := Under.mk counterPoint

private noncomputable def axisLeft : deltaWreath.obj terminalSketch ⟶ counterD :=
  Under.homMk
    { functor := prodLeftFunctor
      map_mem := fun s hs => Or.inl ⟨s, hs, rfl⟩ }
    (by
      apply catPoHom_ext
      refine CategoryTheory.Functor.ext (h_obj := fun ⟨⟨⟩⟩ => rfl) fun a b u => ?_
      rcases a with ⟨⟨⟩⟩
      rcases b with ⟨⟨⟩⟩
      rw [discretePUnit_hom_eq_id u]
      change (𝟙 (wZero, wZero) : (wZero, wZero) ⟶ (wZero, wZero)) =
        𝟙 _ ≫ 𝟙 (wZero, wZero) ≫ 𝟙 _
      simp)

private noncomputable def axisRight : deltaWreath.obj terminalSketch ⟶ counterD :=
  Under.homMk
    { functor := prodRightFunctor
      map_mem := fun s hs => Or.inr (Or.inl ⟨s, hs, rfl⟩) }
    (by
      apply catPoHom_ext
      refine CategoryTheory.Functor.ext (h_obj := fun ⟨⟨⟩⟩ => rfl) fun a b u => ?_
      rcases a with ⟨⟨⟩⟩
      rcases b with ⟨⟨⟩⟩
      rw [discretePUnit_hom_eq_id u]
      change (𝟙 (wZero, wZero) : (wZero, wZero) ⟶ (wZero, wZero)) =
        𝟙 _ ≫ 𝟙 (wZero, wZero) ≫ 𝟙 _
      simp)

private lemma not_adjunction : ¬ Nonempty (deltaWreath ⊣ coCatStar) := by
  rintro ⟨adj⟩
  let f' : terminalSketch ⟶ coCatStar.obj counterD := adj.homEquiv terminalSketch counterD axisLeft
  let g' : terminalSketch ⟶ coCatStar.obj counterD := adj.homEquiv terminalSketch counterD axisRight
  let fg' : discreteBoolSketch ⟶ coCatStar.obj counterD := copairBool f' g'
  let h : deltaWreath.obj discreteBoolSketch ⟶ counterD :=
    (adj.homEquiv discreteBoolSketch counterD).symm fg'
  have hf : deltaWreath.map inlSketch ≫ h = axisLeft := by
    have hnat := adj.homEquiv_naturality_left_symm inlSketch fg'
    rw [inl_copairBool] at hnat
    simpa [h, f'] using hnat.symm
  have hg : deltaWreath.map inrSketch ≫ h = axisRight := by
    have hnat := adj.homEquiv_naturality_left_symm inrSketch fg'
    rw [inr_copairBool] at hnat
    simpa [h, g'] using hnat.symm
  let S : S_mo_513769.Square (WreathObj discreteBoolSketch.obj) :=
    wreathSegalSquare 0 0 (fun _ => ⟨false⟩) (fun _ => ⟨true⟩)
  have hS_mem : S ∈ (deltaWreathSketch discreteBoolSketch).J :=
    Or.inl ⟨0, 0, fun _ => ⟨false⟩, fun _ => ⟨true⟩, rfl⟩
  have hImg_mem : S.map h.right.functor ∈ counterSketch.J :=
    h.right.map_mem S hS_mem
  have htr : (S.map h.right.functor).tr = (wOne, wZero) :=
    congrArg (fun m : deltaWreath.obj terminalSketch ⟶ counterD => m.right.functor.obj wOne) hf
  have hbl : (S.map h.right.functor).bl = (wZero, wOne) :=
    congrArg (fun m : deltaWreath.obj terminalSketch ⟶ counterD => m.right.functor.obj wOne) hg
  rcases hImg_mem with ⟨s, _, hEq⟩ | ⟨s, _, hEq⟩ | ⟨p, hEq⟩
  · have hlen := congrArg (fun q : S_mo_513769.Square (W × W) => q.bl.2.len) hEq
    rw [hbl] at hlen
    exact Nat.one_ne_zero hlen
  · have hlen := congrArg (fun q : S_mo_513769.Square (W × W) => q.tr.1.len) hEq
    rw [htr] at hlen
    exact Nat.one_ne_zero hlen
  · have htr_eq : (S.map h.right.functor).tr = p := congrArg S_mo_513769.Square.tr hEq
    have hbl_eq : (S.map h.right.functor).bl = p := congrArg S_mo_513769.Square.bl hEq
    have hlen := congrArg (fun x : W × W => x.1.len)
      (htr.symm.trans (htr_eq.trans (hbl_eq.symm.trans hbl)))
    exact Nat.one_ne_zero hlen

end OMA.Mo513769Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513769.main) :=
  OMA.Mo513769Proof.not_adjunction
