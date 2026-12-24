import OMAStatements.S_mo_513769

open OMA.S_mo_513769

namespace OMA.P_mo_513769

open CategoryTheory

theorem codisc_po (s : OMA.S_mo_513769.Square (Codiscrete Bool)) :
    IsPushout s.top s.left s.right s.bottom := by
  have w : s.top ≫ s.right = s.left ≫ s.bottom := rfl
  exact IsPushout.of_isColimit (Limits.PushoutCocone.IsColimit.mk (inl := s.right)
    (inr := s.bottom) w (fun c => (Codiscrete.iso s.br c.pt).hom) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl))

def Dsk : CatPo where
  obj := Codiscrete Bool
  instCategory := inferInstance
  J := {s | s.tr = s.bl ∧ s.bl = s.br}
  all_isPushout := fun s _ => codisc_po s
  id_mem := fun _ => ⟨rfl, rfl⟩

def Xsk : CatPo where
  obj := Codiscrete Bool
  instCategory := inferInstance
  J := {s | s.tl = s.tr ∧ s.tr = s.bl ∧ s.bl = s.br}
  all_isPushout := fun s _ => codisc_po s
  id_mem := fun _ => ⟨rfl, rfl, rfl⟩

def Dhom : terminalSketch ⟶ Dsk where
  functor := Codiscrete.functor (fun _ => false)
  map_mem := fun _ _ => ⟨rfl, rfl⟩

def D : CatPoPointed := Under.mk Dhom

def cK : CoCatObj D where
  functor := Codiscrete.functor (fun _ => false)
  obj_zero := rfl
  segal := fun _ _ => ⟨rfl, rfl⟩

def cG : CoCatObj D where
  functor := Codiscrete.functor (fun k => decide (k.len ≠ 0))
  obj_zero := rfl
  segal := fun m n => by
    refine ⟨?_, ?_⟩
    · show Codiscrete.mk (decide ((SimplexCategory.mk (m + 1)).len ≠ 0)) =
        Codiscrete.mk (decide ((SimplexCategory.mk (n + 1)).len ≠ 0))
      simp
    · show Codiscrete.mk (decide ((SimplexCategory.mk (n + 1)).len ≠ 0)) =
        Codiscrete.mk (decide ((SimplexCategory.mk ((m + 1) + (n + 1))).len ≠ 0))
      simp

def cHom (A B : CoCatObj D) : CoCatHom A B where
  natTrans := { app := fun _ => ⟨⟩ }
  app_zero := rfl

theorem cHom_eq {A B : CoCatObj D} (f g : CoCatHom A B) : f = g := by
  cases f; cases g; congr 1; ext; rfl

def mkHom (p : Bool → CoCatObj D) : Xsk ⟶ coCatStar.obj D where
  functor :=
    { obj := fun b => p b.as
      map := fun {A B} _ => cHom (p A.as) (p B.as)
      map_id := fun _ => cHom_eq _ _
      map_comp := fun _ _ => cHom_eq _ _ }
  map_mem := by
    rintro ⟨tl, tr, bl, br, t, l, r, b⟩ ⟨h1, h2, h3⟩ k
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    exact ⟨rfl, rfl⟩

theorem obj_eq (f : deltaWreath.obj Xsk ⟶ D) (w : WreathObj Xsk.obj) :
    f.right.functor.obj w =
      if w.len = 0 then Codiscrete.mk false
      else f.right.functor.obj ⟨1, fun _ => Codiscrete.mk true⟩ := by
  obtain ⟨len, l⟩ := w
  cases len with
  | zero =>
    have hl : l = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hl
    have hw := congrArg (fun h => h.functor.obj ⟨PUnit.unit⟩) (Under.w f)
    exact hw
  | succ m =>
    have h := f.right.map_mem _ (Or.inl ⟨m, 0, l, fun _ => Codiscrete.mk true, rfl⟩)
    exact h.1

theorem inj (f g : deltaWreath.obj Xsk ⟶ D)
    (h : f.right.functor.obj ⟨1, fun _ => Codiscrete.mk true⟩ =
      g.right.functor.obj ⟨1, fun _ => Codiscrete.mk true⟩) : f = g := by
  apply Under.UnderMorphism.ext
  have hEq : ∀ {A B : CatPo} {f g : CatPo.Hom A B}, f.functor = g.functor → f = g := by
    intro _ _ f g h; cases f; cases g; dsimp at h; subst h; rfl
  apply hEq
  refine CategoryTheory.Functor.ext (fun w => ?_) (fun _ _ _ => rfl)
  rw [obj_eq f w, obj_eq g w, h]

end OMA.P_mo_513769

open CategoryTheory

open OMA.P_mo_513769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513769.main) := by
  rintro ⟨adj⟩
  let v : (Xsk ⟶ coCatStar.obj D) → Codiscrete Bool := fun h =>
    ((adj.homEquiv Xsk D).symm h).right.functor.obj ⟨1, fun _ => Codiscrete.mk true⟩
  have vinj : ∀ a b, v a = v b → a = b := fun a b hab =>
    (adj.homEquiv Xsk D).symm.injective (inj _ _ hab)
  let p1 := mkHom (fun _ => cK)
  let p2 := mkHom (fun b => if b then cG else cK)
  let p3 := mkHom (fun b => if b then cK else cG)
  have n12 : p1 ≠ p2 := fun e => by
    have := congrArg (fun q : Xsk ⟶ coCatStar.obj D =>
      ((q.functor.obj (Codiscrete.mk true)).functor.obj (SimplexCategory.mk 1)).as) e
    exact absurd this (by decide)
  have n13 : p1 ≠ p3 := fun e => by
    have := congrArg (fun q : Xsk ⟶ coCatStar.obj D =>
      ((q.functor.obj (Codiscrete.mk false)).functor.obj (SimplexCategory.mk 1)).as) e
    exact absurd this (by decide)
  have n23 : p2 ≠ p3 := fun e => by
    have := congrArg (fun q : Xsk ⟶ coCatStar.obj D =>
      ((q.functor.obj (Codiscrete.mk true)).functor.obj (SimplexCategory.mk 1)).as) e
    exact absurd this (by decide)
  rcases Bool.eq_false_or_eq_true (v p1).as with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (v p2).as with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (v p3).as with h3 | h3
  all_goals first
    | exact n12 (vinj _ _ (congrArg Codiscrete.mk (h1.trans h2.symm)))
    | exact n13 (vinj _ _ (congrArg Codiscrete.mk (h1.trans h3.symm)))
    | exact n23 (vinj _ _ (congrArg Codiscrete.mk (h2.trans h3.symm)))
