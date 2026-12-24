import OMAStatements.S_mo_461633

open CategoryTheory HomotopicalAlgebra

namespace OMA.S_mo_461633_Proof

open OMA.S_mo_461633

universe u

private def liftsProp : MorphismProperty Cat.{u, u} :=
  fun _ _ p => LiftsOutgoing p

private lemma liftsProp_isStableUnderRetracts :
    (liftsProp.{u}).IsStableUnderRetracts where
  of_retract {A B C D f g} r hg := by
    intro e b arr
    let fF := f.toFunctor
    let gF := g.toFunctor
    let ilF := r.i.left.toFunctor
    let irF := r.i.right.toFunctor
    let rlF := r.r.left.toFunctor
    let rrF := r.r.right.toFunctor
    have hli : ∀ x, rlF.obj (ilF.obj x) = x := fun x =>
      congrFun (congrArg Functor.obj (congrArg Cat.Hom.toFunctor r.retract_left)) x
    have hri : ∀ y, rrF.obj (irF.obj y) = y := fun y =>
      congrFun (congrArg Functor.obj (congrArg Cat.Hom.toFunctor r.retract_right)) y
    have hi_comm : ilF ⋙ gF = fF ⋙ irF :=
      congrArg Cat.Hom.toFunctor r.i.w
    have hr_comm : rlF ⋙ fF = gF ⋙ rrF :=
      congrArg Cat.Hom.toFunctor r.r.w
    have he0 : gF.obj (ilF.obj e) = irF.obj (fF.obj e) :=
      Functor.congr_obj hi_comm e
    obtain ⟨c', hc', ψ, hψ⟩ := hg (ilF.obj e) (irF.obj b) (eqToHom he0 ≫ irF.map arr)
    refine ⟨rlF.obj c', ?_, eqToHom (hli e).symm ≫ rlF.map ψ, ?_⟩
    · calc fF.obj (rlF.obj c') = rrF.obj (gF.obj c') := Functor.congr_obj hr_comm c'
        _ = rrF.obj (irF.obj b) := congrArg rrF.obj hc'
        _ = b := hri b
    · have h1 : fF.map (rlF.map ψ) = eqToHom (Functor.congr_obj hr_comm (ilF.obj e)) ≫
          rrF.map (gF.map ψ) ≫ eqToHom (Functor.congr_obj hr_comm c').symm := by
        simpa [Functor.comp_map] using Functor.congr_hom hr_comm ψ
      have h2 : rrF.map (gF.map ψ) ≫ rrF.map (eqToHom hc') =
          rrF.map (eqToHom he0) ≫ rrF.map (irF.map arr) := by
        rw [← Functor.map_comp, hψ, Functor.map_comp]
      have h3 : rrF.map (irF.map arr) =
          eqToHom (hri (fF.obj e)) ≫ arr ≫ eqToHom (hri b).symm := by
        simpa [Functor.comp_map] using
          Functor.congr_hom (congrArg Cat.Hom.toFunctor r.retract_right) arr
      rw [Functor.map_comp, eqToHom_map, h1, Category.assoc, Category.assoc]
      have h5 : eqToHom (Functor.congr_obj hr_comm c').symm ≫
          eqToHom (show fF.obj (rlF.obj c') = b from
            (Functor.congr_obj hr_comm c').trans ((congrArg rrF.obj hc').trans (hri b))) =
          rrF.map (eqToHom hc') ≫ eqToHom (hri b) := by
        rw [eqToHom_map]
        simp
      rw [Category.assoc (rrF.map (gF.map ψ)), h5, ← Category.assoc (rrF.map (gF.map ψ)),
        h2, Category.assoc, h3, eqToHom_map]
      simp

private lemma path_cons_inj {B : Type u} [Category.{u} B]
    {a b₁ b₂ c : B} {p₁ : Quiver.Path a b₁} {e₁ : b₁ ⟶ c}
    {p₂ : Quiver.Path a b₂} {e₂ : b₂ ⟶ c}
    (h : p₁.cons e₁ = p₂.cons e₂) :
    b₁ = b₂ ∧ HEq p₁ p₂ ∧ HEq e₁ e₂ := by
  cases h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma path_comp_left_cancel {B : Type u} [Category.{u} B]
    {x y z : B} (p : Quiver.Path x y) (s₁ s₂ : Quiver.Path y z)
    (h : p.comp s₁ = p.comp s₂) : s₁ = s₂ := by
  induction s₁ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons s₂' g =>
      exfalso
      have hlen := congrArg Quiver.Path.length h
      simp [Quiver.Path.length_comp] at hlen
      omega
  | cons s₁' g₁ ih =>
    cases s₂ with
    | nil =>
      exfalso
      have hlen := congrArg Quiver.Path.length h
      simp [Quiver.Path.length_comp] at hlen
      omega
    | cons s₂' g₂ =>
      simp only [Quiver.Path.comp_cons] at h
      obtain ⟨hb, hp, hg⟩ := path_cons_inj h
      cases hb
      cases eq_of_heq hg
      have hs := ih s₂' (eq_of_heq hp)
      cases hs
      rfl

private lemma path_comp_cons_ne_nil {B : Type u} [Category.{u} B]
    {x y w : B} (p : Quiver.Path x y) (e : y ⟶ w) (s : Quiver.Path w x)
    (h : (p.cons e).comp s = Quiver.Path.nil) : False := by
  have hlen := congrArg Quiver.Path.length h
  simp [Quiver.Path.length_comp] at hlen

private structure PathTreeObj {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) :
    Type u where
  base : A
  tgt : B
  path : Quiver.Path (F.obj base) tgt

private def PathTreeHom {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B} :
    PathTreeObj F → PathTreeObj F → Type u
  | ⟨a₁, _, .nil⟩, ⟨a₂, _, _⟩ => a₁ ⟶ a₂
  | ⟨a₁, b₁, .cons p₁ g₁⟩, ⟨a₂, b₂, p₂⟩ =>
      { d : PSigma (fun (_ : a₁ = a₂) => Quiver.Path b₁ b₂) //
        (d.1 ▸ (p₁.cons g₁)).comp d.2 = p₂ }

private lemma pathTreeHom_cons_subsingleton {A B : Type u} [Category.{u} A] [Category.{u} B]
    {F : A ⥤ B} {a₁ a₂ : A} {b₁' b₁ b₂ : B}
    (p₁ : Quiver.Path (F.obj a₁) b₁') (g₁ : b₁' ⟶ b₁) (p₂ : Quiver.Path (F.obj a₂) b₂) :
    Subsingleton (PathTreeHom (F := F) ⟨a₁, b₁, .cons p₁ g₁⟩ ⟨a₂, b₂, p₂⟩) := by
  constructor
  rintro ⟨⟨h₁, s₁⟩, e₁⟩ ⟨⟨h₂, s₂⟩, e₂⟩
  cases h₁
  have hs : s₁ = s₂ := path_comp_left_cancel (p₁.cons g₁) s₁ s₂ (e₁.trans e₂.symm)
  cases hs
  rfl

private def pathTreeId {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B} :
    (x : PathTreeObj F) → PathTreeHom x x
  | ⟨a, _, .nil⟩ => 𝟙 a
  | ⟨_, _, .cons _ _⟩ => ⟨⟨rfl, .nil⟩, rfl⟩

private def pathTreeComp {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B} :
    {x y z : PathTreeObj F} → PathTreeHom x y → PathTreeHom y z → PathTreeHom x z
  | ⟨_, _, .nil⟩, ⟨_, _, .nil⟩, ⟨_, _, _⟩, f, g => f ≫ g
  | ⟨_, _, .nil⟩, ⟨_, _, .cons _ _⟩, ⟨_, _, _⟩, f, g => f ≫ eqToHom g.1.1
  | ⟨a₁, _, .cons p₁ g₁⟩, ⟨a₂, _, .nil⟩, ⟨_, _, _⟩, f, _ =>
      False.elim (by
        rcases f with ⟨⟨h, s⟩, e⟩
        cases h
        exact path_comp_cons_ne_nil p₁ g₁ s e)
  | ⟨a₁, _, .cons p₁ g₁⟩, ⟨a₂, _, .cons p₂ g₂⟩, ⟨a₃, _, p₃⟩, f, g =>
      ⟨⟨f.1.1.trans g.1.1, f.1.2.comp g.1.2⟩, by
        rcases f with ⟨⟨h₁, s₁⟩, e₁⟩
        rcases g with ⟨⟨h₂, s₂⟩, e₂⟩
        cases h₁
        cases h₂
        dsimp at e₁ e₂ ⊢
        rw [← Quiver.Path.comp_assoc, e₁, e₂]⟩

private instance pathTreeCategory {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) : Category.{u} (PathTreeObj F) where
  Hom := PathTreeHom
  id := pathTreeId
  comp := pathTreeComp
  id_comp := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ f
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => exact Category.id_comp f
      | cons _ _ => exact Category.id_comp f
    | cons p₁' g₁ =>
      exact (pathTreeHom_cons_subsingleton p₁' g₁ p₂).elim _ _
  comp_id := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ f
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => exact Category.comp_id f
      | cons _ _ => exact Category.comp_id f
    | cons p₁' g₁ =>
      exact (pathTreeHom_cons_subsingleton p₁' g₁ p₂).elim _ _
  assoc := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ ⟨a₃, b₃, p₃⟩ ⟨a₄, b₄, p₄⟩ f g h
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil =>
        cases p₃ with
        | nil => exact Category.assoc f g h
        | cons _ _ => exact Category.assoc f g (eqToHom h.1.1)
      | cons p₂' g₂ =>
        cases p₃ with
        | nil =>
          exfalso
          rcases g with ⟨⟨hg, sg⟩, eg⟩
          cases hg
          exact path_comp_cons_ne_nil p₂' g₂ sg eg
        | cons _ _ =>
          rcases g with ⟨⟨hg, sg⟩, eg⟩
          rcases h with ⟨⟨hh, sh⟩, eh⟩
          cases hg
          cases hh
          simp [pathTreeComp]
          rfl
    | cons p₁' g₁ =>
      exact (pathTreeHom_cons_subsingleton p₁' g₁ p₄).elim _ _

private def composePath {B : Type u} [Category.{u} B] :
    {x y : B} → Quiver.Path x y → (x ⟶ y)
  | _, _, .nil => 𝟙 _
  | _, _, .cons p e => composePath p ≫ e

private lemma composePath_comp {B : Type u} [Category.{u} B] {x y z : B}
    (p : Quiver.Path x y) (q : Quiver.Path y z) :
    composePath (p.comp q) = composePath p ≫ composePath q := by
  induction q with
  | nil => simp [composePath]
  | cons q' e ih => simp [Quiver.Path.comp_cons, composePath, ih, Category.assoc]

private def pathTreeProj {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) :
    PathTreeObj F ⥤ B where
  obj x := x.tgt
  map {x y} m :=
    match x, y, m with
    | ⟨_, _, .nil⟩, ⟨_, _, p₂⟩, u => F.map u ≫ composePath p₂
    | ⟨_, _, .cons _ _⟩, ⟨_, _, _⟩, d => composePath d.1.2
  map_id := by
    rintro ⟨a, b, p⟩
    cases p with
    | nil => simp [CategoryStruct.id, pathTreeId, composePath]
    | cons _ _ => simp [CategoryStruct.id, pathTreeId, composePath]
  map_comp := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ ⟨a₃, b₃, p₃⟩ f g
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil =>
        let u : a₁ ⟶ a₂ := f
        let v : a₂ ⟶ a₃ := g
        change F.map (u ≫ v) ≫ composePath p₃ =
          (F.map u ≫ composePath Quiver.Path.nil) ≫ (F.map v ≫ composePath p₃)
        simp [composePath]
      | cons p₂' g₂ =>
        rcases g with ⟨⟨hg, sg⟩, eg⟩
        cases hg
        dsimp at eg
        cases eg
        let u : a₁ ⟶ a₂ := f
        change F.map (u ≫ eqToHom rfl) ≫ composePath ((p₂'.cons g₂).comp sg) =
          (F.map u ≫ composePath (p₂'.cons g₂)) ≫ composePath sg
        simp [composePath_comp, Category.assoc]
    | cons p₁' g₁ =>
      cases p₂ with
      | nil =>
        exfalso
        rcases f with ⟨⟨hf, sf⟩, ef⟩
        cases hf
        exact path_comp_cons_ne_nil p₁' g₁ sf ef
      | cons p₂' g₂ =>
        simp [CategoryStruct.comp, pathTreeComp, composePath_comp]

private def pathTreeIncl {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) :
    A ⥤ PathTreeObj F where
  obj a := ⟨a, F.obj a, .nil⟩
  map u := u
  map_id _ := rfl
  map_comp _ _ := rfl

private def pathTreeInclHom {A B : Cat.{u, u}} (f : A ⟶ B) :
    A ⟶ Cat.of (PathTreeObj f.toFunctor) :=
  Cat.Hom.ofFunctor (pathTreeIncl f.toFunctor)

private def pathTreeProjHom {A B : Cat.{u, u}} (f : A ⟶ B) :
    Cat.of (PathTreeObj f.toFunctor) ⟶ B :=
  Cat.Hom.ofFunctor (pathTreeProj f.toFunctor)

private lemma pathTree_fac {A B : Cat.{u, u}} (f : A ⟶ B) :
    pathTreeInclHom f ≫ pathTreeProjHom f = f := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a₁ a₂ u => ?_)
  change f.toFunctor.map u ≫ composePath Quiver.Path.nil =
    eqToHom rfl ≫ f.toFunctor.map u ≫ eqToHom rfl
  simp [composePath]

private lemma composePath_single {B : Type u} [Category.{u} B] {x y : B} (g : x ⟶ y) :
    composePath (Quiver.Path.nil.cons g) = g := by
  simp [composePath]

private lemma pathTreeProj_lifts {A B : Cat.{u, u}} (f : A ⟶ B) :
    LiftsOutgoing (pathTreeProjHom f) := by
  rintro ⟨a, b, p⟩ b' g
  cases p with
  | nil =>
    let g' : f.toFunctor.obj a ⟶ b' := g
    refine ⟨⟨a, b', .cons .nil g'⟩, rfl, 𝟙 a, ?_⟩
    simp [pathTreeProjHom, pathTreeProj]
    exact composePath_single g'
  | cons p' e' =>
    let g' : b ⟶ b' := g
    refine ⟨⟨a, b', (p'.cons e').cons g'⟩, rfl, ⟨⟨rfl, .cons .nil g'⟩, rfl⟩, ?_⟩
    simp [pathTreeProjHom, pathTreeProj]
    exact composePath_single g'

private def stepHom {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (F.obj a) b₁) (g : b₁ ⟶ b₂) :
    (⟨a, b₁, p⟩ : PathTreeObj F) ⟶ ⟨a, b₂, p.cons g⟩ :=
  match b₁, p with
  | _, .nil => 𝟙 a
  | _, .cons _ _ => ⟨⟨rfl, .cons .nil g⟩, rfl⟩

private def fromNilHom {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    (a : A) {b : B} (p : Quiver.Path (F.obj a) b) :
    (⟨a, F.obj a, .nil⟩ : PathTreeObj F) ⟶ ⟨a, b, p⟩ :=
  𝟙 a

private def suffixHom {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (F.obj a) b₁) (s : Quiver.Path b₁ b₂) :
    (⟨a, b₁, p⟩ : PathTreeObj F) ⟶ ⟨a, b₂, p.comp s⟩ :=
  match b₁, p with
  | _, .nil => 𝟙 a
  | _, .cons _ _ => ⟨⟨rfl, s⟩, rfl⟩

private lemma fromNilHom_step {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (F.obj a) b₁) (g : b₁ ⟶ b₂) :
    fromNilHom (F := F) a p ≫ stepHom a p g = fromNilHom a (p.cons g) := by
  cases p with
  | nil =>
    change (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a
    simp
  | cons _ _ =>
    change (𝟙 a : a ⟶ a) ≫ eqToHom rfl = 𝟙 a
    simp

private lemma suffixHom_cons {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    (a : A) {b₁ b₂ b₃ : B} (p : Quiver.Path (F.obj a) b₁)
    (s : Quiver.Path b₁ b₂) (g : b₂ ⟶ b₃) :
    suffixHom (F := F) a p s ≫ stepHom a (p.comp s) g = suffixHom a p (s.cons g) := by
  cases p with
  | nil =>
    cases s with
    | nil =>
      change (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a
      simp
    | cons _ _ =>
      change (𝟙 a : a ⟶ a) ≫ eqToHom rfl = 𝟙 a
      simp
  | cons p' e =>
    exact (pathTreeHom_cons_subsingleton p' e ((p'.cons e).comp (s.cons g))).elim _ _

section LiftConstruction

variable {A B X Y : Cat.{u, u}} {f : A ⟶ B} {q : X ⟶ Y}
  {t : A ⟶ X} {Bfun : PathTreeObj f.toFunctor ⥤ Y}

private noncomputable def liftData (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) : ∀ {b : B} (p : Quiver.Path (f.toFunctor.obj a) b),
    { x : X // q.toFunctor.obj x = Bfun.obj ⟨a, b, p⟩ }
  | _, .nil => ⟨t.toFunctor.obj a, hobj a⟩
  | _, .cons p g =>
    let prev := liftData hq hobj a p
    let arr : q.toFunctor.obj prev.1 ⟶ Bfun.obj ⟨a, _, p.cons g⟩ :=
      eqToHom prev.2 ≫ Bfun.map (stepHom a p g)
    let h := hq prev.1 _ arr
    ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

private noncomputable def liftStep (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁) (g : b₁ ⟶ b₂) :
    (liftData (Bfun := Bfun) hq hobj a p).1 ⟶ (liftData (Bfun := Bfun) hq hobj a (p.cons g)).1 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (hq (liftData (Bfun := Bfun) hq hobj a p).1 _
      (eqToHom (liftData (Bfun := Bfun) hq hobj a p).2 ≫ Bfun.map (stepHom a p g)))))

private lemma liftStep_spec (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁) (g : b₁ ⟶ b₂) :
    q.toFunctor.map (liftStep (Bfun := Bfun) hq hobj a p g) ≫
      eqToHom (liftData (Bfun := Bfun) hq hobj a (p.cons g)).2 =
      eqToHom (liftData (Bfun := Bfun) hq hobj a p).2 ≫ Bfun.map (stepHom a p g) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (hq (liftData (Bfun := Bfun) hq hobj a p).1 _
      (eqToHom (liftData (Bfun := Bfun) hq hobj a p).2 ≫ Bfun.map (stepHom a p g)))))

private noncomputable def liftFromNil (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) : ∀ {b : B} (p : Quiver.Path (f.toFunctor.obj a) b),
    t.toFunctor.obj a ⟶ (liftData (Bfun := Bfun) hq hobj a p).1
  | _, .nil => 𝟙 _
  | _, .cons p g => liftFromNil hq hobj a p ≫ liftStep hq hobj a p g

private noncomputable def liftSuffix (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁) :
    ∀ {b₂ : B} (s : Quiver.Path b₁ b₂),
      (liftData (Bfun := Bfun) hq hobj a p).1 ⟶ (liftData (Bfun := Bfun) hq hobj a (p.comp s)).1
  | _, .nil => 𝟙 _
  | _, .cons s g => liftSuffix hq hobj a p s ≫ liftStep hq hobj a (p.comp s) g

private lemma liftFromNil_comp (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁) (s : Quiver.Path b₁ b₂) :
    liftFromNil (Bfun := Bfun) hq hobj a (p.comp s) =
      liftFromNil (Bfun := Bfun) hq hobj a p ≫ liftSuffix (Bfun := Bfun) hq hobj a p s := by
  induction s with
  | nil => simp [liftSuffix]
  | cons s' g ih =>
    simp [Quiver.Path.comp_cons, liftFromNil, liftSuffix, ih, Category.assoc]

private lemma liftStep_congr (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ : B} {p₁ p₂ : Quiver.Path (f.toFunctor.obj a) b₁} (h : p₁ = p₂) (g : b₁ ⟶ b₂) :
    liftStep (Bfun := Bfun) hq hobj a p₁ g ≫
      eqToHom (congrArg (fun r => (liftData (Bfun := Bfun) hq hobj a r).1)
        (congrArg (fun r => r.cons g) h)) =
      eqToHom (congrArg (fun r => (liftData (Bfun := Bfun) hq hobj a r).1) h) ≫
        liftStep (Bfun := Bfun) hq hobj a p₂ g := by
  cases h
  simp

private lemma liftSuffix_comp (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ b₃ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁)
    (s₁ : Quiver.Path b₁ b₂) (s₂ : Quiver.Path b₂ b₃) :
    liftSuffix (Bfun := Bfun) hq hobj a p (s₁.comp s₂) ≫
      eqToHom (congrArg (fun r => (liftData (Bfun := Bfun) hq hobj a r).1)
        (Quiver.Path.comp_assoc p s₁ s₂).symm) =
      liftSuffix (Bfun := Bfun) hq hobj a p s₁ ≫
        liftSuffix (Bfun := Bfun) hq hobj a (p.comp s₁) s₂ := by
  induction s₂ with
  | nil => simp [liftSuffix]
  | cons s₂' g ih =>
    simp only [Quiver.Path.comp_cons, liftSuffix, Category.assoc]
    rw [liftStep_congr hq hobj a (Quiver.Path.comp_assoc p s₁ s₂').symm g,
      ← Category.assoc, ih, Category.assoc]

private lemma liftSuffix_comp_eq (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ b₃ : B} {p₁ : Quiver.Path (f.toFunctor.obj a) b₁}
    {p₂ : Quiver.Path (f.toFunctor.obj a) b₂}
    (s₁ : Quiver.Path b₁ b₂) (s₂ : Quiver.Path b₂ b₃) (e₁ : p₁.comp s₁ = p₂) :
    liftSuffix (Bfun := Bfun) hq hobj a p₁ (s₁.comp s₂) ≫
      eqToHom (congrArg (fun r => (liftData (Bfun := Bfun) hq hobj a r).1)
        ((Quiver.Path.comp_assoc p₁ s₁ s₂).symm.trans (congrArg (fun r => r.comp s₂) e₁))) =
      (liftSuffix (Bfun := Bfun) hq hobj a p₁ s₁ ≫
        eqToHom (congrArg (fun r => (liftData (Bfun := Bfun) hq hobj a r).1) e₁)) ≫
        liftSuffix (Bfun := Bfun) hq hobj a p₂ s₂ := by
  cases e₁
  simpa [Category.assoc] using liftSuffix_comp (Bfun := Bfun) hq hobj a p₁ s₁ s₂

private lemma liftFromNil_spec (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b : B} (p : Quiver.Path (f.toFunctor.obj a) b) :
    q.toFunctor.map (liftFromNil (Bfun := Bfun) hq hobj a p) ≫
      eqToHom (liftData (Bfun := Bfun) hq hobj a p).2 =
      eqToHom (hobj a) ≫ Bfun.map (fromNilHom a p) := by
  induction p with
  | nil =>
    change q.toFunctor.map (𝟙 _) ≫ eqToHom (hobj a) = eqToHom (hobj a) ≫ Bfun.map (𝟙 _)
    simp
  | cons p' g ih =>
    simp only [liftFromNil, Functor.map_comp, Category.assoc, liftStep_spec]
    rw [← Category.assoc, ih, Category.assoc, ← Functor.map_comp, fromNilHom_step]

private lemma liftSuffix_spec (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩)
    (a : A) {b₁ b₂ : B} (p : Quiver.Path (f.toFunctor.obj a) b₁) (s : Quiver.Path b₁ b₂) :
    q.toFunctor.map (liftSuffix (Bfun := Bfun) hq hobj a p s) ≫
      eqToHom (liftData (Bfun := Bfun) hq hobj a (p.comp s)).2 =
      eqToHom (liftData (Bfun := Bfun) hq hobj a p).2 ≫ Bfun.map (suffixHom a p s) := by
  induction s with
  | nil =>
    have hid : suffixHom (F := f.toFunctor) a p .nil = 𝟙 (⟨a, b₁, p⟩ : PathTreeObj f.toFunctor) := by
      cases p <;> rfl
    rw [hid]
    simp [liftSuffix]
  | cons s' g ih =>
    simp only [Quiver.Path.comp_cons, liftSuffix, Functor.map_comp, Category.assoc, liftStep_spec]
    rw [← Category.assoc, ih, Category.assoc, ← Functor.map_comp, suffixHom_cons]

private noncomputable def liftFunctor (hq : LiftsOutgoing q)
    (hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) = Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩) :
    PathTreeObj f.toFunctor ⥤ X where
  obj x := (liftData (Bfun := Bfun) hq hobj x.base x.path).1
  map {x y} m :=
    match x, y, m with
    | ⟨_, _, .nil⟩, ⟨a₂, _, p₂⟩, u =>
        t.toFunctor.map u ≫ liftFromNil (Bfun := Bfun) hq hobj a₂ p₂
    | ⟨a₁, _, .cons p₁ g₁⟩, ⟨a₂, _, p₂⟩, d =>
        eqToHom (by cases d.1.1; rfl) ≫
          liftSuffix (Bfun := Bfun) hq hobj a₂ (d.1.1 ▸ (p₁.cons g₁)) d.1.2 ≫
            eqToHom (by rw [d.2])
  map_id := by
    rintro ⟨a, b, p⟩
    cases p with
    | nil =>
      change t.toFunctor.map (𝟙 a) ≫ 𝟙 _ = 𝟙 _
      simp
    | cons _ _ =>
      change eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl = 𝟙 _
      simp
  map_comp := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ ⟨a₃, b₃, p₃⟩ m₁ m₂
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil =>
        let u : a₁ ⟶ a₂ := m₁
        let v : a₂ ⟶ a₃ := m₂
        change t.toFunctor.map (u ≫ v) ≫ liftFromNil hq hobj a₃ p₃ =
          (t.toFunctor.map u ≫ 𝟙 _) ≫ (t.toFunctor.map v ≫ liftFromNil hq hobj a₃ p₃)
        simp [Category.assoc]
      | cons p₂' g₂ =>
        rcases m₂ with ⟨⟨h, s⟩, e⟩
        cases h
        dsimp at e
        cases e
        let u : a₁ ⟶ a₂ := m₁
        change t.toFunctor.map (u ≫ eqToHom rfl) ≫
            liftFromNil hq hobj a₂ ((p₂'.cons g₂).comp s) =
          (t.toFunctor.map u ≫ liftFromNil hq hobj a₂ (p₂'.cons g₂)) ≫
            (eqToHom rfl ≫ liftSuffix hq hobj a₂ (p₂'.cons g₂) s ≫ eqToHom rfl)
        simp [liftFromNil_comp, Category.assoc]
    | cons p₁' g₁ =>
      cases p₂ with
      | nil =>
        exfalso
        rcases m₁ with ⟨⟨h, s⟩, e⟩
        cases h
        exact path_comp_cons_ne_nil p₁' g₁ s e
      | cons p₂' g₂ =>
        rcases m₁ with ⟨⟨h₁, s₁⟩, e₁⟩
        rcases m₂ with ⟨⟨h₂, s₂⟩, e₂⟩
        cases h₁
        cases h₂
        dsimp at e₁ e₂
        cases e₂
        change eqToHom rfl ≫ liftSuffix hq hobj a₁ (p₁'.cons g₁) (s₁.comp s₂) ≫ eqToHom _ =
          (eqToHom rfl ≫ liftSuffix hq hobj a₁ (p₁'.cons g₁) s₁ ≫ eqToHom _) ≫
            (eqToHom rfl ≫ liftSuffix hq hobj a₁ (p₂'.cons g₂) s₂ ≫ eqToHom rfl)
        simpa [Category.assoc] using
          liftSuffix_comp_eq (Bfun := Bfun) hq hobj a₁ s₁ s₂ e₁

private lemma pathTreeIncl_llp {A B : Cat.{u, u}} (f : A ⟶ B) :
    (liftsProp.{u}).llp (pathTreeInclHom f) := by
  intro X Y q hq0
  have hq : LiftsOutgoing q := hq0
  refine ⟨fun {t bfun} sq => CommSq.HasLift.mk' ?_⟩
  let Bfun : PathTreeObj f.toFunctor ⥤ Y := bfun.toFunctor
  have hcomm : t.toFunctor ⋙ q.toFunctor = pathTreeIncl f.toFunctor ⋙ Bfun :=
    congrArg Cat.Hom.toFunctor sq.w
  have hobj : ∀ a : A, q.toFunctor.obj (t.toFunctor.obj a) =
      Bfun.obj ⟨a, f.toFunctor.obj a, .nil⟩ :=
    fun a => Functor.congr_obj hcomm a
  let L : Cat.of (PathTreeObj f.toFunctor) ⟶ X := Cat.Hom.ofFunctor (liftFunctor (Bfun := Bfun) hq hobj)
  refine ⟨L, ?_, ?_⟩
  · apply Cat.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a₁ a₂ u => ?_)
    change t.toFunctor.map u ≫ 𝟙 _ = eqToHom rfl ≫ t.toFunctor.map u ≫ eqToHom rfl
    simp
  · apply Cat.ext
    refine CategoryTheory.Functor.ext
      (fun x => (liftData (Bfun := Bfun) hq hobj x.base x.path).2) ?_
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ m
    cases p₁ with
    | nil =>
      let u : a₁ ⟶ a₂ := m
      let u' : (⟨a₁, f.toFunctor.obj a₁, .nil⟩ : PathTreeObj f.toFunctor) ⟶
          ⟨a₂, f.toFunctor.obj a₂, .nil⟩ := u
      have hcomp : m = u' ≫ fromNilHom a₂ p₂ := by
        cases p₂ with
        | nil => exact (Category.comp_id u).symm
        | cons _ _ => exact (Category.comp_id u).symm
      have hsq_hom : q.toFunctor.map (t.toFunctor.map u) =
          eqToHom (hobj a₁) ≫ Bfun.map u' ≫ eqToHom (hobj a₂).symm := by
        simpa [Functor.comp_map, pathTreeIncl] using Functor.congr_hom hcomm u
      change q.toFunctor.map (t.toFunctor.map u ≫ liftFromNil (Bfun := Bfun) hq hobj a₂ p₂) =
        eqToHom (hobj a₁) ≫ Bfun.map m ≫
          eqToHom (liftData (Bfun := Bfun) hq hobj a₂ p₂).2.symm
      rw [Functor.map_comp, hsq_hom]
      have hspec := liftFromNil_spec (Bfun := Bfun) hq hobj a₂ p₂
      have hspec' : q.toFunctor.map (liftFromNil (Bfun := Bfun) hq hobj a₂ p₂) =
          eqToHom (hobj a₂) ≫ Bfun.map (fromNilHom a₂ p₂) ≫
            eqToHom (liftData (Bfun := Bfun) hq hobj a₂ p₂).2.symm := by
        rw [← Category.assoc, ← hspec, Category.assoc]
        simp
      rw [hspec', Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, ← Category.assoc (Bfun.map u'), ← Functor.map_comp, ← hcomp]
    | cons p₁' g₁ =>
      rcases m with ⟨⟨h, s⟩, e⟩
      cases h
      dsimp at e
      cases e
      have hspec := liftSuffix_spec (Bfun := Bfun) hq hobj a₁ (p₁'.cons g₁) s
      change q.toFunctor.map (eqToHom rfl ≫ liftSuffix (Bfun := Bfun) hq hobj a₁ (p₁'.cons g₁) s ≫ eqToHom rfl) =
        eqToHom (liftData (Bfun := Bfun) hq hobj a₁ (p₁'.cons g₁)).2 ≫
          Bfun.map (⟨⟨rfl, s⟩, rfl⟩ :
            (⟨a₁, b₁, .cons p₁' g₁⟩ : PathTreeObj f.toFunctor) ⟶
              ⟨a₁, b₂, (p₁'.cons g₁).comp s⟩) ≫
            eqToHom (liftData (Bfun := Bfun) hq hobj a₁ ((p₁'.cons g₁).comp s)).2.symm
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hm : (⟨⟨rfl, s⟩, rfl⟩ :
          (⟨a₁, b₁, .cons p₁' g₁⟩ : PathTreeObj f.toFunctor) ⟶
            ⟨a₁, b₂, (p₁'.cons g₁).comp s⟩) = suffixHom a₁ (p₁'.cons g₁) s :=
        (pathTreeHom_cons_subsingleton p₁' g₁ ((p₁'.cons g₁).comp s)).elim _ _
      rw [hm, ← Category.assoc, ← hspec, Category.assoc]
      simp

end LiftConstruction

private def modelCategoryCat : ModelCategory Cat.{u, u} :=
  letI : CategoryWithFibrations Cat.{u, u} := ⟨liftsProp.{u}⟩
  letI : CategoryWithCofibrations Cat.{u, u} := ⟨(liftsProp.{u}).llp⟩
  letI : CategoryWithWeakEquivalences Cat.{u, u} := ⟨⊤⟩
  { categoryWithFibrations := inferInstance
    categoryWithCofibrations := inferInstance
    categoryWithWeakEquivalences := inferInstance
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := show (⊤ : MorphismProperty Cat.{u, u}).HasTwoOutOfThreeProperty from inferInstance
    cm3a := ⟨fun _ _ => trivial⟩
    cm3b := liftsProp_isStableUnderRetracts
    cm3c := show (liftsProp.{u}).llp.IsStableUnderRetracts from inferInstance
    cm4a := fun i p hi _ hp => by
      have hi' : (liftsProp.{u}).llp i := (cofibration_iff i).mp hi
      have hp' : liftsProp.{u} p := (fibration_iff p).mp hp
      exact hi' p hp'
    cm4b := fun i p hi hp _ => by
      have hi' : (liftsProp.{u}).llp i := (cofibration_iff i).mp hi
      have hp' : liftsProp.{u} p := (fibration_iff p).mp hp
      exact hi' p hp'
    cm5a := ⟨fun f => Nonempty.intro
      { Z := Cat.of (PathTreeObj f.toFunctor)
        i := pathTreeInclHom f
        p := pathTreeProjHom f
        fac := pathTree_fac f
        hi := ⟨pathTreeIncl_llp f, trivial⟩
        hp := pathTreeProj_lifts f }⟩
    cm5b := ⟨fun f => Nonempty.intro
      { Z := Cat.of (PathTreeObj f.toFunctor)
        i := pathTreeInclHom f
        p := pathTreeProjHom f
        fac := pathTree_fac f
        hi := pathTreeIncl_llp f
        hp := ⟨pathTreeProj_lifts f, trivial⟩ }⟩ }

end OMA.S_mo_461633_Proof

theorem OMA.solution : type_of% @OMA.S_mo_461633.main := by
  exact ⟨OMA.S_mo_461633_Proof.modelCategoryCat, fun _ => Iff.rfl⟩
