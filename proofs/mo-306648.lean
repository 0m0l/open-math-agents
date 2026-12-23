import OMAStatements.S_mo_306648

open OMA.S_mo_306648
open CategoryTheory Opposite

namespace OMA.P_mo_306648

abbrev Dl := SimplexCategoryᵒᵖ

abbrev X0 : Cat.{0, 0} := Cat.of Dl

def sg (j : Fin 2) : (op (SimplexCategory.mk (1)) : Dl) ⟶ op (SimplexCategory.mk (0)) := (SimplexCategory.const (SimplexCategory.mk (0)) (SimplexCategory.mk (1)) j).op

def tau : (op (SimplexCategory.mk (0)) : Dl) ⟶ op (SimplexCategory.mk (1)) := (SimplexCategory.const (SimplexCategory.mk (1)) (SimplexCategory.mk (0)) 0).op

lemma ts (j : Fin 2) : tau ≫ sg j = 𝟙 _ :=
  Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero _)

lemma four {w : Dl} (A B : (op (SimplexCategory.mk (1)) : Dl) ⟶ w) (P Q : w ⟶ op (SimplexCategory.mk (0)))
    (h1 : A ≫ P = sg 1) (h2 : A ≫ Q = sg 0) (h3 : B ≫ P = sg 0) (h4 : B ≫ Q = sg 1) :
    False := by
  have e : ∀ {f g : (op (SimplexCategory.mk (1)) : Dl) ⟶ op (SimplexCategory.mk (0))}, f = g →
      f.unop.toOrderHom 0 = g.unop.toOrderHom 0 := by
    rintro f g rfl; rfl
  have k1 : (A.unop.toOrderHom (P.unop.toOrderHom 0) : Fin 2) = 1 := e h1
  have k2 : (A.unop.toOrderHom (Q.unop.toOrderHom 0) : Fin 2) = 0 := e h2
  have k3 : (B.unop.toOrderHom (P.unop.toOrderHom 0) : Fin 2) = 0 := e h3
  have k4 : (B.unop.toOrderHom (Q.unop.toOrderHom 0) : Fin 2) = 1 := e h4
  rcases le_total (P.unop.toOrderHom 0) (Q.unop.toOrderHom 0) with h | h
  · have := A.unop.toOrderHom.monotone h
    rw [k1, k2] at this
    revert this; decide
  · have := B.unop.toOrderHom.monotone h
    rw [k3, k4] at this
    revert this; decide

lemma four' {w a1 a2 z1 z2 : Dl} (A : a1 ⟶ w) (B : a2 ⟶ w) (P : w ⟶ z1) (Q : w ⟶ z2)
    (h1 : Arrow.mk (A ≫ P) = Arrow.mk (sg 1)) (h2 : Arrow.mk (A ≫ Q) = Arrow.mk (sg 0))
    (h3 : Arrow.mk (B ≫ P) = Arrow.mk (sg 0)) (h4 : Arrow.mk (B ≫ Q) = Arrow.mk (sg 1)) :
    False := by
  obtain ⟨e1, e2, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1
  obtain ⟨e3, e4, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h4
  subst e1 e2 e3 e4
  rw [Arrow.mk_inj] at h1 h2 h3 h4
  exact four A B P Q h1 h2 h3 h4

lemma end_comm (u : Dl) (h : ∀ f g : u ⟶ u, f ≫ g = g ≫ f) : u = op (SimplexCategory.mk (0)) := by
  obtain ⟨⟨n⟩⟩ := u
  cases n with
  | zero => rfl
  | succ n =>
    exfalso
    have := congrArg (fun f => f.unop.toOrderHom 0)
      (h (SimplexCategory.const (SimplexCategory.mk (n+1)) (SimplexCategory.mk (n+1)) 0).op
        (SimplexCategory.const (SimplexCategory.mk (n+1)) (SimplexCategory.mk (n+1)) (Fin.last _)).op)
    have h2 : (0 : Fin (n+2)) = Fin.last (n+1) := this
    exact absurd (congrArg Fin.val h2) (by simp)

lemma key (u : Dl) (D : Dl ⥤ Dl ⥤ Dl) (hL : D.obj u = 𝟭 Dl)
    (hR : ∀ (a a' : Dl) (f : a ⟶ a'), Arrow.mk ((D.map f).app u) = Arrow.mk f) : False := by
  have aux : ∀ (K : Dl ⥤ Dl) (_ : K = 𝟭 Dl) (θ : K ⟶ K) (f : u ⟶ u)
      (_ : Arrow.mk (θ.app u) = Arrow.mk f) (g : u ⟶ u), g ≫ f = f ≫ g := by
    intro K hK θ f hθ g
    subst hK
    have h2 : θ.app u = f := (Arrow.mk_inj _ _).1 hθ
    have := θ.naturality g
    rw [h2] at this
    exact this
  have hc : ∀ f g : u ⟶ u, f ≫ g = g ≫ f :=
    fun f g => (aux (D.obj u) hL (D.map f) f (hR u u f) g).symm
  obtain rfl := end_comm u hc
  have hLm : ∀ {x y : Dl} (g : x ⟶ y), Arrow.mk ((D.obj (op (SimplexCategory.mk (0)))).map g) = Arrow.mk g := by
    intro x y g; rw [hL]; rfl
  refine four' ((D.map tau).app (op (SimplexCategory.mk (1)))) ((D.obj (op (SimplexCategory.mk (1)))).map tau)
    ((D.map (sg 0)).app (op (SimplexCategory.mk (1))) ≫ (D.obj (op (SimplexCategory.mk (0)))).map (sg 1))
    ((D.map (sg 1)).app (op (SimplexCategory.mk (1))) ≫ (D.obj (op (SimplexCategory.mk (0)))).map (sg 0)) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ts, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]
    exact hLm _
  · rw [← Category.assoc, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ts, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]
    exact hLm _
  · rw [← Category.assoc, (D.map (sg 0)).naturality tau, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ts, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hR _ _ _
  · rw [← Category.assoc, (D.map (sg 1)).naturality tau, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ts, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hR _ _ _

lemma arrow_congr {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    {X Y : C} (f : X ⟶ Y) : Arrow.mk (F.map f) = Arrow.mk (G.map f) := by
  subst h; rfl

lemma arrow_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y X' Y' : C}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (F.map f) = Arrow.mk (F.map g) :=
  congrArg F.mapArrow.obj h

lemma arrow_nat {P Q P1 Q1 : Dl ⥤ Dl} (θ : P ⟶ Q) (hP : P1 = P) (hQ : Q1 = Q) (ν : P1 ⟶ Q1)
    (h : ∀ b, Arrow.mk (ν.app b) = Arrow.mk (θ.app b)) : Arrow.mk ν = Arrow.mk θ := by
  subst hP hQ
  congr 1
  ext b
  exact (Arrow.mk_inj _ _).1 (h b)

def Sθ {P Q : Dl ⥤ Dl} (θ : P ⟶ Q) : Fin 2 × Dl ⥤ Dl :=
  CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ θ)

def P0 (i : Fin 2) : Dl ⥤ Fin 2 × Dl := ((CategoryTheory.Functor.const Dl).obj i).prod' (𝟭 Dl)

def ψ0 : P0 0 ⟶ P0 1 where
  app b := (homOfLE (by decide : (0 : Fin 2) ≤ 1), 𝟙 b)
  naturality X Y g := by
    apply Prod.ext
    · rfl
    · show g ≫ 𝟙 Y = 𝟙 X ≫ g
      simp

lemma P0S {P Q : Dl ⥤ Dl} (θ : P ⟶ Q) : P0 0 ⋙ Sθ θ = P :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y g => by
    change 𝟙 _ ≫ P.map g = 𝟙 _ ≫ P.map g ≫ 𝟙 _
    simp)

lemma P1S {P Q : Dl ⥤ Dl} (θ : P ⟶ Q) : P0 1 ⋙ Sθ θ = Q :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y g => by
    change 𝟙 _ ≫ Q.map g = 𝟙 _ ≫ Q.map g ≫ 𝟙 _
    simp)

lemma whisk {P Q : Dl ⥤ Dl} (θ : P ⟶ Q) :
    Arrow.mk (CategoryTheory.Functor.whiskerRight ψ0 (Sθ θ)) = Arrow.mk θ :=
  arrow_nat θ (P0S θ) (P1S θ) _ (fun b => congrArg Arrow.mk
    (show (Sθ θ).map (ψ0.app b) = θ.app b by
      change θ.app b ≫ Q.map (𝟙 b) = θ.app b
      simp))

lemma gen {P Q : Dl ⥤ Dl} (θ : P ⟶ Q) {u : Dl} {z z' : Fin 2 × Dl} {m : z ⟶ z'}
    (hz : z = ((0 : Fin 2), u)) (hz' : z' = ((1 : Fin 2), u))
    (hm : Arrow.mk m.2 = Arrow.mk (𝟙 u)) :
    Arrow.mk ((Sθ θ).map m) = Arrow.mk (θ.app u) := by
  subst hz hz'
  have hm' : m.2 = 𝟙 u := (Arrow.mk_inj _ _).1 hm
  have : (Sθ θ).map m = θ.app u := by
    change θ.app u ≫ Q.map m.2 = θ.app u
    rw [hm', CategoryTheory.Functor.map_id, Category.comp_id]
  exact congrArg Arrow.mk this

end OMA.P_mo_306648

open OMA.P_mo_306648
theorem OMA.solution : type_of% @OMA.S_mo_306648.main := by
  rintro ⟨G, hG⟩
  revert hG
  obtain ⟨F, ε, δ, -, hl, hr⟩ := G
  intro hG
  change F = T at hG
  subst hG
  have hEo : ∀ (X : Cat.{0, 0}) (S : Dl ⥤ X),
      (ε.app X).toFunctor.obj S = S.obj ((ε.app X0).toFunctor.obj (𝟭 Dl)) :=
    fun X S => CategoryTheory.Functor.congr_obj
      (congrArg Cat.Hom.toFunctor (ε.naturality (Cat.Hom.ofFunctor (C := X0) (D := X) S))) (𝟭 Dl)
  have hY : ∀ (P Q : Dl ⥤ Dl) (θ : P ⟶ Q),
      Arrow.mk ((ε.app X0).toFunctor.map θ) =
        Arrow.mk (θ.app ((ε.app X0).toFunctor.obj (𝟭 Dl))) := by
    intro P Q θ
    have hS := congrArg Cat.Hom.toFunctor
      (ε.naturality (Cat.Hom.ofFunctor (C := Cat.of (Fin 2 × Dl)) (D := X0) (Sθ θ)))
    have a1 := arrow_congr hS ψ0
    have hsnd := congrArg Cat.Hom.toFunctor
      (ε.naturality (Cat.Hom.ofFunctor (C := Cat.of (Fin 2 × Dl)) (D := X0) (CategoryTheory.Prod.snd (Fin 2) Dl)))
    have a2 := arrow_congr hsnd ψ0
    have hw : CategoryTheory.Functor.whiskerRight ψ0 (CategoryTheory.Prod.snd (Fin 2) Dl) = 𝟙 (𝟭 Dl) := by ext; rfl
    have hw2 : (ε.app X0).toFunctor.map (X := 𝟭 Dl) (Y := 𝟭 Dl)
        (CategoryTheory.Functor.whiskerRight ψ0 (CategoryTheory.Prod.snd (Fin 2) Dl)) = 𝟙 _ := by
      rw [hw]; exact (ε.app X0).toFunctor.map_id _
    have hm2 : Arrow.mk ((ε.app (Cat.of (Fin 2 × Dl))).toFunctor.map ψ0).2 =
        Arrow.mk (𝟙 ((ε.app X0).toFunctor.obj (𝟭 Dl))) := by
      refine a2.symm.trans ?_
      change Arrow.mk ((ε.app X0).toFunctor.map (X := 𝟭 Dl) (Y := 𝟭 Dl)
        (CategoryTheory.Functor.whiskerRight ψ0 (CategoryTheory.Prod.snd (Fin 2) Dl))) = _
      rw [hw2]
    refine (arrow_map (ε.app X0).toFunctor (whisk θ)).symm.trans (a1.trans ?_)
    exact gen θ (hEo (Cat.of (Fin 2 × Dl)) (P0 0)) (hEo (Cat.of (Fin 2 × Dl)) (P0 1)) hm2
  have hL := (hEo (T.obj X0) ((δ.app X0).toFunctor.obj (𝟭 Dl))).symm.trans
    (CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (hl X0)) (𝟭 Dl))
  have hDE := CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (hr X0)) (𝟭 Dl)
  exact key ((ε.app X0).toFunctor.obj (𝟭 Dl)) ((δ.app X0).toFunctor.obj (𝟭 Dl)) hL
    (fun a a' f => (hY _ _ (((δ.app X0).toFunctor.obj (𝟭 Dl)).map f)).symm.trans
      (arrow_congr hDE f))
