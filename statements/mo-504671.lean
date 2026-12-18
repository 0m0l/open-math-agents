import Mathlib.Init

/-!
# MathOverflow 504671: The unstraightening of the unstraightening functor

For a small category $K$, the Grothendieck construction (unstraightening) yields
the functor
$$P_K : \mathrm{Fun}(K, \mathrm{Cat}) \xrightarrow{\mathrm{Un}_K} \mathrm{coCart}_{/K}
  \longrightarrow \mathrm{Cat}_{/K} \xrightarrow{\text{forget}} \mathrm{Cat},
  \qquad F \longmapsto \int_K F,$$
whose own unstraightening is a coCartesian fibration
$$\pi_{P_K} : \int_{\mathrm{Fun}(K, \mathrm{Cat})} P_K \longrightarrow \mathrm{Fun}(K, \mathrm{Cat}).$$
On the other hand, unstraightening the evaluation functor
$$\mathrm{ev}_K : \mathrm{Fun}(K, \mathrm{Cat}) \times K \longrightarrow \mathrm{Cat},
  \qquad (F, k) \longmapsto F(k),$$
and post-composing with the first projection yields
$$q_{\mathrm{ev}_K} = \mathrm{pr}_1 \circ \pi_{\mathrm{ev}_K} :
  \int_{\mathrm{Fun}(K, \mathrm{Cat}) \times K} \mathrm{ev}_K \longrightarrow \mathrm{Fun}(K, \mathrm{Cat}).$$

We formalize from first principles (using only `Mathlib.Init`) small categories,
functors, natural transformations, the Grothendieck construction, coCartesian
morphisms and coCartesian fibrations, and state:
1. **General iterated unstraightening (Fubini) theorem**: for any small categories
   $A, K$ and any functor $E : A \times K \to \mathrm{Cat}$, both
   $\pi_{P_E} : \int_A P_E \to A$ and $q_E = \mathrm{pr}_1 \circ \pi_E : \int_{A \times K} E \to A$
   are coCartesian fibrations, there is a canonical isomorphism of coCartesian
   fibrations $\int_A P_E \cong \int_{A \times K} E$ over $A$ commuting with the
   projection to $K$, and a morphism in $\int_{A \times K} E$ is $q_E$-coCartesian
   iff its $K$-component and fiber component are both isomorphisms.
2. **Direct answer to MO 504671**: for every small category $K$, both
   $\pi_{P_K} : \int P_K \to \mathrm{Fun}(K, \mathrm{Cat})$ and
   $q_{\mathrm{ev}_K} : \int \mathrm{ev}_K \to \mathrm{Fun}(K, \mathrm{Cat})$
   are coCartesian fibrations, they are canonically isomorphic as coCartesian
   fibrations over $\mathrm{Fun}(K, \mathrm{Cat})$ (commuting with the projection
   to $K$), and for every $F \in \mathrm{Fun}(K, \mathrm{Cat})$ both fibers over
   $F$ are isomorphic to $\int_K F$.
3. **Composition and characterization**: composition of coCartesian fibrations is
   a coCartesian fibration, and a morphism $\langle u, \alpha \rangle$ in $\int_B F$
   is $\pi_F$-coCartesian iff $\alpha$ is an isomorphism in the target fiber.
4. **Non-degenerate walking-arrow witness**: over $K = \mathbf{2} = \{0 \to 1\}$,
   there exist two morphisms in $\int \mathrm{ev}_{\mathbf{2}}$ showing that
   $\pi_{\mathrm{ev}_{\mathbf{2}}}$-coCartesianity over
   $\mathrm{Fun}(\mathbf{2}, \mathrm{Cat}) \times \mathbf{2}$ is strictly weaker
   than $q_{\mathrm{ev}_{\mathbf{2}}}$-coCartesianity over $\mathrm{Fun}(\mathbf{2}, \mathrm{Cat})$.
-/

namespace OMA.S_mo_504671

universe u u₁ u₂ u₃

/-- A small category with objects and morphisms in `Type u`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of its source and target objects. -/
def SmallCat.reidx (C : SmallCat.{u}) {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- A morphism in a small category is an isomorphism if it has a two-sided inverse. -/
def SmallCat.IsIso (C : SmallCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A functor between small categories. -/
structure CatFunctor (C : SmallCat.{u₁}) (D : SmallCat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on a small category. -/
def CatFunctor.id (C : SmallCat.{u}) : CatFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def CatFunctor.comp {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {E : SmallCat.{u₃}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An isomorphism of small categories. -/
structure CatIso (C : SmallCat.{u₁}) (D : SmallCat.{u₂}) where
  toFun : CatFunctor C D
  invFun : CatFunctor D C
  left_inv : CatFunctor.comp invFun toFun = CatFunctor.id C
  right_inv : CatFunctor.comp toFun invFun = CatFunctor.id D

/-- A natural transformation between parallel functors. -/
structure CatNatTrans {C : SmallCat.{u₁}} {D : SmallCat.{u₂}}
    (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- The identity natural transformation. -/
def CatNatTrans.id {C : SmallCat.{u₁}} {D : SmallCat.{u₂}}
    (F : CatFunctor C D) : CatNatTrans F F where
  app X := D.id (F.obj X)
  naturality f := by rw [D.id_comp, D.comp_id]

/-- Vertical composition of natural transformations. -/
def CatNatTrans.comp {C : SmallCat.{u₁}} {D : SmallCat.{u₂}}
    {F G H : CatFunctor C D}
    (θ : CatNatTrans G H) (η : CatNatTrans F G) : CatNatTrans F H where
  app X := D.comp (θ.app X) (η.app X)
  naturality {X Y} f := by
    rw [D.assoc, η.naturality f, ← D.assoc, θ.naturality f, D.assoc]

/-- The category of small categories (`SmallCat.{u}`) and functors between them. -/
abbrev CatCat : SmallCat.{u + 1} where
  Obj := SmallCat.{u}
  Hom C D := ULift.{u + 1} (CatFunctor C D)
  id C := ULift.up (CatFunctor.id C)
  comp G F := ULift.up (CatFunctor.comp G.down F.down)
  id_comp F := by cases F with | up f => cases f; rfl
  comp_id F := by cases F with | up f => cases f; rfl
  assoc _ _ _ := rfl

/-- The product of two small categories. -/
abbrev ProdCat (A : SmallCat.{u₁}) (B : SmallCat.{u₂}) :
    SmallCat.{max u₁ u₂} where
  Obj := A.Obj × B.Obj
  Hom p q := A.Hom p.1 q.1 × B.Hom p.2 q.2
  id p := (A.id p.1, B.id p.2)
  comp g f := (A.comp g.1 f.1, B.comp g.2 f.2)
  id_comp f := by
    cases f
    exact Prod.ext (A.id_comp _) (B.id_comp _)
  comp_id f := by
    cases f
    exact Prod.ext (A.comp_id _) (B.comp_id _)
  assoc h g f := by
    cases h; cases g; cases f
    exact Prod.ext (A.assoc _ _ _) (B.assoc _ _ _)

/-- First projection from a product category. -/
def ProdCat.fst (A : SmallCat.{u₁}) (B : SmallCat.{u₂}) :
    CatFunctor (ProdCat A B) A where
  obj p := p.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Second projection from a product category. -/
def ProdCat.snd (A : SmallCat.{u₁}) (B : SmallCat.{u₂}) :
    CatFunctor (ProdCat A B) B where
  obj p := p.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor category `Fun(K, C)` of functors `K → C` and natural transformations. -/
abbrev FunCat (K : SmallCat.{u₁}) (C : SmallCat.{u₂}) :
    SmallCat.{max u₁ u₂} where
  Obj := CatFunctor K C
  Hom F G := CatNatTrans F G
  id F := CatNatTrans.id F
  comp θ η := CatNatTrans.comp θ η
  id_comp η := by
    cases η with
    | mk app nat =>
      simp only [CatNatTrans.comp, CatNatTrans.id]
      congr 1
      funext X
      exact C.id_comp (app X)
  comp_id η := by
    cases η with
    | mk app nat =>
      simp only [CatNatTrans.comp, CatNatTrans.id]
      congr 1
      funext X
      exact C.comp_id (app X)
  assoc ζ θ η := by
    cases ζ; cases θ; cases η
    simp only [CatNatTrans.comp]
    congr 1
    funext X
    exact C.assoc _ _ _

/-- The Grothendieck construction (unstraightening) `∫_B F` of a functor
    `F : B → Cat`. -/
abbrev Grothendieck {B : SmallCat.{u₁}}
    (F : CatFunctor B (CatCat.{u})) :
    SmallCat.{max u₁ u} where
  Obj := (b : B.Obj) × (F.obj b).Obj
  Hom p q := (f : B.Hom p.1 q.1) × (F.obj q.1).Hom ((F.map f).down.obj p.2) q.2
  id p :=
    ⟨B.id p.1,
      (F.obj p.1).reidx (congrArg (fun G => G.down.obj p.2) (F.map_id p.1)).symm rfl
        ((F.obj p.1).id p.2)⟩
  comp {p q r} β α :=
    ⟨B.comp β.1 α.1,
      (F.obj r.1).comp β.2
        ((F.obj r.1).reidx (congrArg (fun G => G.down.obj p.2) (F.map_comp β.1 α.1)).symm rfl
          ((F.map β.1).down.map α.2))⟩
  id_comp {p q} α := by
    have sigma_heq : ∀ {γ : Type u₁} {δ : γ → Type u} {a₁ a₂ : γ} {b₁ : δ a₁} {b₂ : δ a₂},
        a₁ = a₂ → HEq b₁ b₂ → (⟨a₁, b₁⟩ : Sigma δ) = ⟨a₂, b₂⟩ :=
      fun ha hb => by cases ha; cases eq_of_heq hb; rfl
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    cases p with
    | mk b x =>
      cases q with
      | mk b' y =>
        cases α with
        | mk f φ =>
          refine sigma_heq (B.id_comp f) ?_
          have hid : (F.map (B.id b')).down = CatFunctor.id (F.obj b') :=
            congrArg ULift.down (F.map_id b')
          have hpsi := reidx_heq (congrArg (fun G => G.down.obj y) (F.map_id b')).symm rfl
            ((F.obj b').id y)
          have hchi1 := reidx_heq
            (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') f)).symm rfl
            ((F.map (B.id b')).down.map φ)
          have hchi2 : HEq ((F.map (B.id b')).down.map φ) φ := by
            generalize hG : (F.map (B.id b')).down = G
            rw [hG] at hid
            cases hid
            rfl
          have hre1 : ∀ {z : (F.obj b').Obj} (hz : z = y) (ψ : (F.obj b').Hom z y),
              HEq ψ ((F.obj b').id y) →
              ∀ {w : (F.obj b').Obj} (χ : (F.obj b').Hom w z),
                HEq ((F.obj b').comp ψ χ) χ := by
            intro z hz ψ hψ w χ
            cases hz; cases eq_of_heq hψ; exact heq_of_eq ((F.obj b').id_comp χ)
          exact HEq.trans
            (hre1 (congrArg (fun G => G.down.obj y) (F.map_id b')) _ hpsi _)
            (HEq.trans hchi1 hchi2)
  comp_id {p q} α := by
    have sigma_heq : ∀ {γ : Type u₁} {δ : γ → Type u} {a₁ a₂ : γ} {b₁ : δ a₁} {b₂ : δ a₂},
        a₁ = a₂ → HEq b₁ b₂ → (⟨a₁, b₁⟩ : Sigma δ) = ⟨a₂, b₂⟩ :=
      fun ha hb => by cases ha; cases eq_of_heq hb; rfl
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (G : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (G.map f₁) (G.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    cases p with
    | mk b x =>
      cases q with
      | mk b' y =>
        cases α with
        | mk f φ =>
          refine sigma_heq (B.comp_id f) ?_
          have h1 : B.comp f (B.id b) = f := B.comp_id f
          have ha := reidx_heq
            (congrArg (fun G => G.down.obj x) (F.map_comp f (B.id b))).symm rfl
            ((F.map f).down.map
              ((F.obj b).reidx (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl
                ((F.obj b).id x)))
          have hb := map_heq (F.map f).down
            (congrArg (fun G => G.down.obj x) (F.map_id b)) rfl
            (reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl
              ((F.obj b).id x))
          have harg := HEq.trans ha (HEq.trans hb (heq_of_eq ((F.map f).down.map_id x)))
          have hcomp_id : ∀ {w : (F.obj b').Obj} (hw : w = (F.map f).down.obj x)
              (ψ : (F.obj b').Hom w ((F.map f).down.obj x)),
              HEq ψ ((F.obj b').id ((F.map f).down.obj x)) →
              HEq ((F.obj b').comp φ ψ) φ := by
            intro w hw ψ hψ
            cases hw; cases eq_of_heq hψ; exact heq_of_eq ((F.obj b').comp_id φ)
          exact hcomp_id (congrArg (fun G => G.down.obj x) (congrArg F.map h1)) _ harg
  assoc {p q r s} γ β α := by
    have sigma_heq : ∀ {γ' : Type u₁} {δ : γ' → Type u} {a₁ a₂ : γ'} {b₁ : δ a₁} {b₂ : δ a₂},
        a₁ = a₂ → HEq b₁ b₂ → (⟨a₁, b₁⟩ : Sigma δ) = ⟨a₂, b₂⟩ :=
      fun ha hb => by cases ha; cases eq_of_heq hb; rfl
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (G : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (G.map f₁) (G.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    have comp_heq : ∀ {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
        {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq g₁ g₂ → HEq f₁ f₂ → HEq (C.comp g₁ f₁) (C.comp g₂ f₂) :=
      by intro _ _ _ _ _ _ _ hX hY hZ _ _ _ _ hg hf
         cases hX; cases hY; cases hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl
    cases p with
    | mk b₀ x₀ =>
      cases q with
      | mk b₁ x₁ =>
        cases r with
        | mk b₂ x₂ =>
          cases s with
          | mk b₃ x₃ =>
            cases γ with
            | mk h ψ =>
              cases β with
              | mk g χ =>
                cases α with
                | mk f φ =>
                  refine sigma_heq (B.assoc h g f) ?_
                  have ha₁ := reidx_heq
                    (congrArg (fun G => G.down.obj x₁) (F.map_comp h g)).symm rfl
                    ((F.map h).down.map χ)
                  have ha₂a := reidx_heq
                    (congrArg (fun G => G.down.obj x₀) (F.map_comp (B.comp h g) f)).symm rfl
                    ((F.map (B.comp h g)).down.map φ)
                  have ha₂b : HEq ((F.map (B.comp h g)).down.map φ)
                      ((F.map h).down.map ((F.map g).down.map φ)) := by
                    have hmc : (F.map (B.comp h g)).down =
                        CatFunctor.comp (F.map h).down (F.map g).down :=
                      congrArg ULift.down (F.map_comp h g)
                    generalize hM : (F.map (B.comp h g)).down = M
                    rw [hM] at hmc
                    cases hmc
                    rfl
                  have ha₂ := HEq.trans ha₂a ha₂b
                  have hb₁a := reidx_heq
                    (congrArg (fun G => G.down.obj x₀) (F.map_comp h (B.comp g f))).symm rfl
                    ((F.map h).down.map
                      ((F.obj b₂).comp χ
                        ((F.obj b₂).reidx
                          (congrArg (fun G => G.down.obj x₀) (F.map_comp g f)).symm rfl
                          ((F.map g).down.map φ))))
                  have hb₁b := map_heq (F.map h).down
                    (congrArg (fun G => G.down.obj x₀) (F.map_comp g f)) rfl
                    (comp_heq (congrArg (fun G => G.down.obj x₀) (F.map_comp g f)) rfl rfl
                      (HEq.refl χ)
                      (reidx_heq (congrArg (fun G => G.down.obj x₀) (F.map_comp g f)).symm rfl
                        ((F.map g).down.map φ)))
                  have hb₁ := HEq.trans hb₁a (HEq.trans hb₁b
                    (heq_of_eq ((F.map h).down.map_comp χ ((F.map g).down.map φ))))
                  have hu₁ : (F.map (B.comp h g)).down.obj x₁ =
                      (F.map h).down.obj ((F.map g).down.obj x₁) :=
                    congrArg (fun G => G.down.obj x₁) (F.map_comp h g)
                  have hu₂L : (F.map (B.comp (B.comp h g) f)).down.obj x₀ =
                      (F.map h).down.obj ((F.map g).down.obj ((F.map f).down.obj x₀)) := by
                    rw [F.map_comp, F.map_comp]; rfl
                  have hu₂R : (F.map (B.comp h (B.comp g f))).down.obj x₀ =
                      (F.map h).down.obj ((F.map g).down.obj ((F.map f).down.obj x₀)) := by
                    rw [F.map_comp, F.map_comp]; rfl
                  have hL := comp_heq hu₂L hu₁ rfl
                    (comp_heq hu₁ rfl rfl (HEq.refl ψ) ha₁) ha₂
                  have hR := comp_heq hu₂R rfl rfl (HEq.refl ψ) hb₁
                  exact HEq.trans hL (HEq.trans
                    (heq_of_eq ((F.obj b₃).assoc ψ ((F.map h).down.map χ)
                      ((F.map h).down.map ((F.map g).down.map φ))))
                    (HEq.symm hR))

/-- Canonical projection functor `π_F : ∫_B F → B`. -/
def Grothendieck.proj {B : SmallCat.{u₁}}
    (F : CatFunctor B (CatCat.{u})) :
    CatFunctor (Grothendieck F) B where
  obj p := p.1
  map α := α.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functoriality of the Grothendieck construction on natural transformations
    `η : F ⇒ G`. -/
def Grothendieck.map {B : SmallCat.{u₁}}
    {F G : CatFunctor B (CatCat.{u})}
    (η : CatNatTrans F G) :
    CatFunctor (Grothendieck F) (Grothendieck G) where
  obj p := ⟨p.1, (η.app p.1).down.obj p.2⟩
  map {p q} α :=
    ⟨α.1,
      (G.obj q.1).reidx (congrArg (fun H => H.down.obj p.2) (η.naturality α.1)) rfl
        ((η.app q.1).down.map α.2)⟩
  map_id p := by
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (H : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (H.map f₁) (H.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    cases p with
    | mk b x =>
      apply congrArg (Sigma.mk (B.id b))
      apply eq_of_heq
      have h1 := reidx_heq (congrArg (fun H => H.down.obj x) (η.naturality (B.id b))) rfl
        ((η.app b).down.map
          ((F.obj b).reidx (congrArg (fun H => H.down.obj x) (F.map_id b)).symm rfl
            ((F.obj b).id x)))
      have h2 := map_heq (η.app b).down
        (congrArg (fun H => H.down.obj x) (F.map_id b)) rfl
        (reidx_heq (congrArg (fun H => H.down.obj x) (F.map_id b)).symm rfl ((F.obj b).id x))
      have h3 := heq_of_eq ((η.app b).down.map_id x)
      have h4 := reidx_heq
        (congrArg (fun H => H.down.obj ((η.app b).down.obj x)) (G.map_id b)).symm rfl
        ((G.obj b).id ((η.app b).down.obj x))
      exact HEq.trans h1 (HEq.trans h2 (HEq.trans h3 (HEq.symm h4)))
  map_comp {p q r} β α := by
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (H : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (H.map f₁) (H.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    have comp_heq : ∀ {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
        {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq g₁ g₂ → HEq f₁ f₂ → HEq (C.comp g₁ f₁) (C.comp g₂ f₂) :=
      by intro _ _ _ _ _ _ _ hX hY hZ _ _ _ _ hg hf
         cases hX; cases hY; cases hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl
    cases p with
    | mk b₀ x₀ =>
      cases q with
      | mk b₁ x₁ =>
        cases r with
        | mk b₂ x₂ =>
          cases β with
          | mk g χ =>
            cases α with
            | mk f φ =>
              apply congrArg (Sigma.mk (B.comp g f))
              apply eq_of_heq
              have hL1 := reidx_heq
                (congrArg (fun H => H.down.obj x₀) (η.naturality (B.comp g f))) rfl
                ((η.app b₂).down.map
                  ((F.obj b₂).comp χ
                    ((F.obj b₂).reidx (congrArg (fun H => H.down.obj x₀) (F.map_comp g f)).symm rfl
                      ((F.map g).down.map φ))))
              have hL2 := map_heq (η.app b₂).down
                (congrArg (fun H => H.down.obj x₀) (F.map_comp g f)) rfl
                (comp_heq (congrArg (fun H => H.down.obj x₀) (F.map_comp g f)) rfl rfl (HEq.refl χ)
                  (reidx_heq (congrArg (fun H => H.down.obj x₀) (F.map_comp g f)).symm rfl
                    ((F.map g).down.map φ)))
              have hL3 := heq_of_eq ((η.app b₂).down.map_comp χ ((F.map g).down.map φ))
              have hswap : HEq ((η.app b₂).down.map ((F.map g).down.map φ))
                  ((G.map g).down.map ((η.app b₁).down.map φ)) := by
                have hnat : CatFunctor.comp (η.app b₂).down (F.map g).down =
                    CatFunctor.comp (G.map g).down (η.app b₁).down :=
                  congrArg ULift.down (η.naturality g)
                change HEq ((CatFunctor.comp (η.app b₂).down (F.map g).down).map φ)
                  ((CatFunctor.comp (G.map g).down (η.app b₁).down).map φ)
                generalize hM : CatFunctor.comp (η.app b₂).down (F.map g).down = M
                rw [hM] at hnat
                cases hnat
                rfl
              have ha₁ := reidx_heq
                (congrArg (fun H => H.down.obj x₁) (η.naturality g)) rfl
                ((η.app b₂).down.map χ)
              have ha₂a := reidx_heq
                (congrArg (fun H => H.down.obj ((η.app b₀).down.obj x₀)) (G.map_comp g f)).symm rfl
                ((G.map g).down.map
                  ((G.obj b₁).reidx (congrArg (fun H => H.down.obj x₀) (η.naturality f)) rfl
                    ((η.app b₁).down.map φ)))
              have ha₂b := map_heq (G.map g).down
                (congrArg (fun H => H.down.obj x₀) (η.naturality f)).symm rfl
                (reidx_heq (congrArg (fun H => H.down.obj x₀) (η.naturality f)) rfl
                  ((η.app b₁).down.map φ))
              have ha₂ := HEq.trans ha₂a (HEq.trans ha₂b (HEq.symm hswap))
              have hu₁ : (G.map g).down.obj ((η.app b₁).down.obj x₁) =
                  (η.app b₂).down.obj ((F.map g).down.obj x₁) :=
                (congrArg (fun H => H.down.obj x₁) (η.naturality g)).symm
              have hu₂ : (G.map (B.comp g f)).down.obj ((η.app b₀).down.obj x₀) =
                  (η.app b₂).down.obj ((F.map g).down.obj ((F.map f).down.obj x₀)) :=
                (congrArg (fun H => H.down.obj x₀) (η.naturality (B.comp g f))).symm.trans
                  (congrArg (η.app b₂).down.obj (congrArg (fun H => H.down.obj x₀) (F.map_comp g f)))
              have hR := comp_heq hu₂ hu₁ rfl ha₁ ha₂
              exact HEq.trans hL1 (HEq.trans hL2 (HEq.trans hL3 (HEq.symm hR)))

/-- Fix `a : A.Obj` in a bifunctor `E : A × K → Cat` to obtain `E(a, -) : K → Cat`. -/
def sliceFunctor {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) (a : A.Obj) :
    CatFunctor K (CatCat.{u}) where
  obj k := E.obj (a, k)
  map u := E.map (A.id a, u)
  map_id k := E.map_id (a, k)
  map_comp {k₀ k₁ k₂} v u := by
    have h : (ProdCat A K).comp (X := (a, k₀)) (Y := (a, k₁)) (Z := (a, k₂))
        (A.id a, v) (A.id a, u) = (A.id a, K.comp v u) :=
      Prod.ext (A.id_comp (A.id a)) rfl
    rw [← h, E.map_comp]

/-- A morphism `f : a → a'` in `A` induces a natural transformation `E(a, -) ⇒ E(a', -)`. -/
def sliceNatTrans {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) {a a' : A.Obj} (f : A.Hom a a') :
    CatNatTrans (sliceFunctor E a) (sliceFunctor E a') where
  app k := E.map (X := (a, k)) (Y := (a', k)) (f, K.id k)
  naturality {k k'} u := by
    change CatCat.comp (E.map (X := (a, k')) (Y := (a', k')) (f, K.id k'))
        (E.map (X := (a, k)) (Y := (a, k')) (A.id a, u)) =
      CatCat.comp (E.map (X := (a', k)) (Y := (a', k')) (A.id a', u))
        (E.map (X := (a, k)) (Y := (a', k)) (f, K.id k))
    rw [← E.map_comp, ← E.map_comp]
    congr 1
    exact Prod.ext ((A.comp_id f).trans (A.id_comp f).symm)
      ((K.id_comp u).trans (K.comp_id u).symm)

/-- The curried Grothendieck functor `P_E : A → Cat` sending `a ↦ ∫_K E(a, -)`. -/
abbrev CurriedGrothendieck {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor A (CatCat.{max u₂ u}) where
  obj a := Grothendieck (sliceFunctor E a)
  map f := ULift.up (Grothendieck.map (sliceNatTrans E f))
  map_id a := by
    have functor_ext : ∀ {C D : SmallCat.{max u₂ u}} {F G : CatFunctor C D},
        (F.obj = G.obj) → (∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) → F = G := by
      intro C D F G hobj hmap
      cases F; cases G; dsimp at hobj hmap; subst hobj
      congr; funext X Y f; exact eq_of_heq (hmap f)
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    apply congrArg ULift.up
    refine functor_ext ?_ ?_
    · funext p
      cases p with
      | mk k x =>
        apply congrArg (Sigma.mk k)
        exact congrArg (fun H => H.down.obj x) (E.map_id (a, k))
    · intro p q α
      cases p with
      | mk k x =>
        cases q with
        | mk k' y =>
          cases α with
          | mk u φ =>
            have h1 := reidx_heq
              (congrArg (fun H => H.down.obj x) ((sliceNatTrans E (A.id a)).naturality u)) rfl
              ((E.map (X := (a, k')) (Y := (a, k')) (A.id a, K.id k')).down.map φ)
            have h2 : HEq ((E.map (X := (a, k')) (Y := (a, k')) (A.id a, K.id k')).down.map φ) φ := by
              have hid : (E.map (X := (a, k')) (Y := (a, k')) (A.id a, K.id k')).down =
                  CatFunctor.id (E.obj (a, k')) :=
                congrArg ULift.down (E.map_id (a, k'))
              generalize hM : (E.map (X := (a, k')) (Y := (a, k')) (A.id a, K.id k')).down = M
              rw [hM] at hid
              cases hid
              rfl
            have hpair : ∀ {x₁ x₂ : (E.obj (a, k)).Obj} {y₁ y₂ : (E.obj (a, k')).Obj}
                (hx : x₁ = x₂) (hy : y₁ = y₂)
                (ψ₁ : (E.obj (a, k')).Hom ((sliceFunctor E a).map u |>.down.obj x₁) y₁)
                (ψ₂ : (E.obj (a, k')).Hom ((sliceFunctor E a).map u |>.down.obj x₂) y₂),
                HEq ψ₁ ψ₂ →
                HEq (⟨u, ψ₁⟩ : (Grothendieck (sliceFunctor E a)).Hom ⟨k, x₁⟩ ⟨k', y₁⟩)
                    (⟨u, ψ₂⟩ : (Grothendieck (sliceFunctor E a)).Hom ⟨k, x₂⟩ ⟨k', y₂⟩) :=
              fun hx hy _ _ hψ => by cases hx; cases hy; cases eq_of_heq hψ; rfl
            exact hpair (congrArg (fun H => H.down.obj x) (E.map_id (a, k)))
              (congrArg (fun H => H.down.obj y) (E.map_id (a, k'))) _ _ (HEq.trans h1 h2)
  map_comp {a₀ a₁ a₂} g f := by
    have functor_ext : ∀ {C D : SmallCat.{max u₂ u}} {F G : CatFunctor C D},
        (F.obj = G.obj) → (∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) → F = G := by
      intro C D F G hobj hmap
      cases F; cases G; dsimp at hobj hmap; subst hobj
      congr; funext X Y f; exact eq_of_heq (hmap f)
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (H : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (H.map f₁) (H.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    have hnat_comp : sliceNatTrans E (A.comp g f) =
        CatNatTrans.comp (sliceNatTrans E g) (sliceNatTrans E f) := by
      simp only [sliceNatTrans, CatNatTrans.comp]
      congr 1
      funext k
      have h : (ProdCat A K).comp (X := (a₀, k)) (Y := (a₁, k)) (Z := (a₂, k))
          (g, K.id k) (f, K.id k) = (A.comp g f, K.id k) :=
        Prod.ext rfl (K.id_comp (K.id k))
      rw [← h, E.map_comp]; rfl
    apply congrArg ULift.up
    rw [hnat_comp]
    refine functor_ext rfl ?_
    intro p q α
    cases p with
    | mk k x =>
      cases q with
      | mk k' y =>
        cases α with
        | mk u φ =>
          apply heq_of_eq
          apply congrArg (Sigma.mk u)
          apply eq_of_heq
          have h1 := reidx_heq
            (congrArg (fun H => H.down.obj x)
              ((CatNatTrans.comp (sliceNatTrans E g) (sliceNatTrans E f)).naturality u)) rfl
            (((CatNatTrans.comp (sliceNatTrans E g) (sliceNatTrans E f)).app k').down.map φ)
          have h2a := reidx_heq
            (congrArg (fun H => H.down.obj (((sliceNatTrans E f).app k).down.obj x))
              ((sliceNatTrans E g).naturality u)) rfl
            (((sliceNatTrans E g).app k').down.map
              (((sliceFunctor E a₁).obj k').reidx
                (congrArg (fun H => H.down.obj x) ((sliceNatTrans E f).naturality u)) rfl
                (((sliceNatTrans E f).app k').down.map φ)))
          have h2b := map_heq ((sliceNatTrans E g).app k').down
            (congrArg (fun H => H.down.obj x) ((sliceNatTrans E f).naturality u)).symm rfl
            (reidx_heq (congrArg (fun H => H.down.obj x) ((sliceNatTrans E f).naturality u)) rfl
              (((sliceNatTrans E f).app k').down.map φ))
          exact HEq.trans h1 (HEq.symm (HEq.trans h2a h2b))

/-- The evaluation functor `ev_K : Fun(K, Cat) × K → Cat`. -/
def EvalFunctor (K : SmallCat.{u}) :
    CatFunctor (ProdCat (FunCat K (CatCat.{u})) K) (CatCat.{u}) where
  obj p := p.1.obj p.2
  map {p q} f := ULift.up (CatFunctor.comp (q.1.map f.2).down (f.1.app p.2).down)
  map_id p := by
    apply congrArg ULift.up
    have h : (p.1.map (K.id p.2)).down = CatFunctor.id (p.1.obj p.2) :=
      congrArg ULift.down (p.1.map_id p.2)
    change CatFunctor.comp (p.1.map (K.id p.2)).down (CatFunctor.id (p.1.obj p.2)) =
      CatFunctor.id (p.1.obj p.2)
    rw [h]
    rfl
  map_comp {p q r} g f := by
    apply congrArg ULift.up
    have hmc : (r.1.map (K.comp g.2 f.2)).down =
        CatFunctor.comp (r.1.map g.2).down (r.1.map f.2).down :=
      congrArg ULift.down (r.1.map_comp g.2 f.2)
    have hnat : CatFunctor.comp (g.1.app q.2).down (q.1.map f.2).down =
        CatFunctor.comp (r.1.map f.2).down (g.1.app p.2).down :=
      congrArg ULift.down (g.1.naturality f.2)
    change CatFunctor.comp (r.1.map (K.comp g.2 f.2)).down
        (CatFunctor.comp (g.1.app p.2).down (f.1.app p.2).down) =
      CatFunctor.comp (CatFunctor.comp (r.1.map g.2).down (g.1.app q.2).down)
        (CatFunctor.comp (q.1.map f.2).down (f.1.app p.2).down)
    rw [hmc]
    change CatFunctor.comp (r.1.map g.2).down
        (CatFunctor.comp (CatFunctor.comp (r.1.map f.2).down (g.1.app p.2).down) (f.1.app p.2).down) =
      CatFunctor.comp (r.1.map g.2).down
        (CatFunctor.comp (CatFunctor.comp (g.1.app q.2).down (q.1.map f.2).down) (f.1.app p.2).down)
    rw [hnat]

/-- The unstraightening-then-forget functor `P_K : Fun(K, Cat) → Cat`
    sending `F ↦ ∫_K F` and `η ↦ ∫_K η`. -/
abbrev UnstraightenFunctor (K : SmallCat.{u}) :
    CatFunctor (FunCat K (CatCat.{u})) (CatCat.{u}) where
  obj F := Grothendieck F
  map η := ULift.up (Grothendieck.map η)
  map_id F := by
    have functor_ext : ∀ {C D : SmallCat.{u}} {F₁ F₂ : CatFunctor C D},
        (F₁.obj = F₂.obj) → (∀ {X Y} (f : C.Hom X Y), HEq (F₁.map f) (F₂.map f)) → F₁ = F₂ := by
      intro C D F₁ F₂ hobj hmap
      cases F₁; cases F₂; dsimp at hobj hmap; subst hobj
      congr; funext X Y f; exact eq_of_heq (hmap f)
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    apply congrArg ULift.up
    refine functor_ext (by funext p; cases p; rfl) ?_
    intro p q α
    cases p with
    | mk k x =>
      cases q with
      | mk k' y =>
        cases α with
        | mk u φ =>
          apply heq_of_eq
          apply congrArg (Sigma.mk u)
          exact eq_of_heq (reidx_heq
            (congrArg (fun H => H.down.obj x) ((CatNatTrans.id F).naturality u)) rfl φ)
  map_comp {F G H} θ η := by
    have functor_ext : ∀ {C D : SmallCat.{u}} {F₁ F₂ : CatFunctor C D},
        (F₁.obj = F₂.obj) → (∀ {X Y} (f : C.Hom X Y), HEq (F₁.map f) (F₂.map f)) → F₁ = F₂ := by
      intro C D F₁ F₂ hobj hmap
      cases F₁; cases F₂; dsimp at hobj hmap; subst hobj
      congr; funext X Y f; exact eq_of_heq (hmap f)
    have reidx_heq : ∀ {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
        (hX : X = X') (hY : Y = Y') (f : C.Hom X Y), HEq (C.reidx hX hY f) f :=
      fun hX hY _ => by cases hX; cases hY; rfl
    have map_heq : ∀ {C D : SmallCat.{u}} (M : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂},
        HEq f₁ f₂ → HEq (M.map f₁) (M.map f₂) :=
      by intro _ _ _ _ _ _ _ hX hY _ _ hf; cases hX; cases hY; cases eq_of_heq hf; rfl
    apply congrArg ULift.up
    refine functor_ext rfl ?_
    intro p q α
    cases p with
    | mk k x =>
      cases q with
      | mk k' y =>
        cases α with
        | mk u φ =>
          apply heq_of_eq
          apply congrArg (Sigma.mk u)
          apply eq_of_heq
          have h1 := reidx_heq
            (congrArg (fun M => M.down.obj x) ((CatNatTrans.comp θ η).naturality u)) rfl
            ((θ.app k').down.map ((η.app k').down.map φ))
          have h2a := reidx_heq
            (congrArg (fun M => M.down.obj ((η.app k).down.obj x)) (θ.naturality u)) rfl
            ((θ.app k').down.map
              ((G.obj k').reidx (congrArg (fun M => M.down.obj x) (η.naturality u)) rfl
                ((η.app k').down.map φ)))
          have h2b := map_heq (θ.app k').down
            (congrArg (fun M => M.down.obj x) (η.naturality u)).symm rfl
            (reidx_heq (congrArg (fun M => M.down.obj x) (η.naturality u)) rfl
              ((η.app k').down.map φ))
          exact HEq.trans h1 (HEq.symm (HEq.trans h2a h2b))

/-- The strict fiber category `p⁻¹(b)` of a functor `p : E → B` over `b : B.Obj`. -/
def FiberCat {E : SmallCat.{u₁}} {B : SmallCat.{u₂}}
    (p : CatFunctor E B) (b : B.Obj) : SmallCat.{u₁} where
  Obj := { x : E.Obj // p.obj x = b }
  Hom x y := { f : E.Hom x.1 y.1 // B.reidx x.2 y.2 (p.map f) = B.id b }
  id x := ⟨E.id x.1, by
    cases x with
    | mk x hx =>
      cases hx
      exact p.map_id x⟩
  comp {x y z} g f := ⟨E.comp g.1 f.1, by
    have hstep : ∀ {b₁ b₂ b₃ : B.Obj} (h₁ : b₁ = b) (h₂ : b₂ = b) (h₃ : b₃ = b)
        (v : B.Hom b₂ b₃) (u : B.Hom b₁ b₂),
        B.reidx h₂ h₃ v = B.id b → B.reidx h₁ h₂ u = B.id b →
        B.reidx h₁ h₃ (B.comp v u) = B.id b := by
      intro b₁ b₂ b₃ h₁ h₂ h₃ v u hv hu
      cases h₁; cases h₂; cases h₃
      change B.comp v u = B.id b
      have hv' : v = B.id b := hv
      have hu' : u = B.id b := hu
      rw [hv', hu', B.id_comp]
    rw [p.map_comp]
    exact hstep x.2 y.2 z.2 (p.map g.1) (p.map f.1) g.2 f.2⟩
  id_comp f := Subtype.ext (E.id_comp f.1)
  comp_id f := Subtype.ext (E.comp_id f.1)
  assoc h g f := Subtype.ext (E.assoc h.1 g.1 f.1)

/-- A morphism `f : x → y` in `E` is `p`-coCartesian (Grothendieck opCartesian)
    if every `g : x → z` and `v : p(y) → p(z)` with `v ∘ p(f) = p(g)` admits
    a unique lift `h : y → z` with `h ∘ f = g` and `p(h) = v`. -/
def IsCoCartesian {E : SmallCat.{u₁}} {B : SmallCat.{u₂}}
    (p : CatFunctor E B) {x y : E.Obj} (f : E.Hom x y) : Prop :=
  ∀ (z : E.Obj) (g : E.Hom x z) (v : B.Hom (p.obj y) (p.obj z)),
    B.comp v (p.map f) = p.map g →
    (∃ h : E.Hom y z, E.comp h f = g ∧ p.map h = v) ∧
    (∀ h₁ h₂ : E.Hom y z,
      E.comp h₁ f = g → p.map h₁ = v →
      E.comp h₂ f = g → p.map h₂ = v → h₁ = h₂)

/-- A functor `p : E → B` is a coCartesian fibration (Grothendieck opfibration)
    if every base morphism `u : p(x) → b` admits a `p`-coCartesian lift starting at `x`. -/
def IsCoCartesianFibration {E : SmallCat.{u₁}} {B : SmallCat.{u₂}}
    (p : CatFunctor E B) : Prop :=
  ∀ (x : E.Obj) (b : B.Obj) (u : B.Hom (p.obj x) b),
    ∃ (y : E.Obj) (hy : p.obj y = b) (f : E.Hom x y),
      B.reidx rfl hy (p.map f) = u ∧ IsCoCartesian p f

/-- An isomorphism of coCartesian fibrations over a fixed base category `B`. -/
structure CoCartIso {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p₁ : CatFunctor E₁ B) (p₂ : CatFunctor E₂ B) where
  toFun : CatFunctor E₁ E₂
  invFun : CatFunctor E₂ E₁
  left_inv : CatFunctor.comp invFun toFun = CatFunctor.id E₁
  right_inv : CatFunctor.comp toFun invFun = CatFunctor.id E₂
  comm_to : CatFunctor.comp p₂ toFun = p₁
  comm_inv : CatFunctor.comp p₁ invFun = p₂
  preserves_cocart : ∀ {x y : E₁.Obj} (f : E₁.Hom x y),
    IsCoCartesian p₁ f → IsCoCartesian p₂ (toFun.map f)
  reflects_cocart : ∀ {x y : E₁.Obj} (f : E₁.Hom x y),
    IsCoCartesian p₂ (toFun.map f) → IsCoCartesian p₁ f

/-- The walking arrow category `2 = {false → true}`. -/
def WalkingArrow : SmallCat.{0} where
  Obj := Bool
  Hom b₁ b₂ := PLift (b₁ = false ∨ b₂ = true)
  id b := ⟨by cases b <;> simp⟩
  comp {b₁ b₂ b₃} g f := ⟨by
    cases b₁ <;> cases b₂ <;> cases b₃
    · left; rfl
    · right; rfl
    · cases f.down with
      | inl h => left; exact h
      | inr h =>
        cases g.down with
        | inl h' => cases h'
        | inr h' => right; exact h'
    · right; rfl
    · cases f.down with
      | inl h => cases h
      | inr h => cases h
    · right; rfl
    · cases g.down with
      | inl h => cases h
      | inr h => cases h
    · right; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Projection `∫_A P_E → K` extracting the `K`-component of an object or morphism
    in the iterated Grothendieck construction. -/
def iteratedProjK {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck (CurriedGrothendieck E)) K where
  obj p := p.2.1
  map α := α.2.1
  map_id p := by
    have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck (sliceFunctor E p.1)).Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (f : (Grothendieck (sliceFunctor E p.1)).Hom x₁ y₁),
        HEq ((Grothendieck (sliceFunctor E p.1)).reidx hx hy f).1 f.1 :=
      fun hx hy _ => by cases hx; cases hy; rfl
    exact eq_of_heq (hfst
      (congrArg (fun G => G.down.obj p.2) ((CurriedGrothendieck E).map_id p.1)).symm rfl
      ((Grothendieck (sliceFunctor E p.1)).id p.2))
  map_comp {p q r} β α := by
    have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck (sliceFunctor E r.1)).Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (f : (Grothendieck (sliceFunctor E r.1)).Hom x₁ y₁),
        HEq ((Grothendieck (sliceFunctor E r.1)).reidx hx hy f).1 f.1 :=
      fun hx hy _ => by cases hx; cases hy; rfl
    exact congrArg (K.comp β.2.1) (eq_of_heq (hfst
      (congrArg (fun G => G.down.obj p.2) ((CurriedGrothendieck E).map_comp β.1 α.1)).symm rfl
      (((CurriedGrothendieck E).map β.1).down.map α.2)))

/-- Projection `∫_{Fun(K, Cat)} P_K → K` extracting the `K`-component. -/
def unstraightenProjK (K : SmallCat.{u}) :
    CatFunctor (Grothendieck (UnstraightenFunctor K)) K where
  obj p := p.2.1
  map α := α.2.1
  map_id p := by
    have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck p.1).Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (f : (Grothendieck p.1).Hom x₁ y₁),
        HEq ((Grothendieck p.1).reidx hx hy f).1 f.1 :=
      fun hx hy _ => by cases hx; cases hy; rfl
    exact eq_of_heq (hfst
      (congrArg (fun G => G.down.obj p.2) ((UnstraightenFunctor K).map_id p.1)).symm rfl
      ((Grothendieck p.1).id p.2))
  map_comp {p q r} β α := by
    have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck r.1).Obj}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (f : (Grothendieck r.1).Hom x₁ y₁),
        HEq ((Grothendieck r.1).reidx hx hy f).1 f.1 :=
      fun hx hy _ => by cases hx; cases hy; rfl
    exact congrArg (K.comp β.2.1) (eq_of_heq (hfst
      (congrArg (fun G => G.down.obj p.2) ((UnstraightenFunctor K).map_comp β.1 α.1)).symm rfl
      (((UnstraightenFunctor K).map β.1).down.map α.2)))

/-- Main theorem (MO 504671):
    1. General iterated unstraightening (Fubini) theorem for any `E : A × K → Cat`.
    2. Direct answer for `P_K : Fun(K, Cat) → Cat` and `ev_K : Fun(K, Cat) × K → Cat`:
       both unstraightenings are coCartesian fibrations over `Fun(K, Cat)`, they are
       canonically isomorphic as coCartesian fibrations over `Fun(K, Cat)` (also
       commuting with projection to `K`), and their fibers over every `F` are
       isomorphic to `∫_K F`.
    3. Composition of coCartesian fibrations and exact isomorphism characterization
       of coCartesian morphisms in `∫_B F`.
    4. Non-degenerate concrete witness over the walking arrow `K = WalkingArrow`
       separating `π_{ev}`-coCartesian morphisms from `(pr₁ ∘ π_{ev})`-coCartesian
       morphisms. -/
theorem main :
    -- (1) General iterated unstraightening (Fubini) theorem for any E : A × K → Cat
    (∀ (A : SmallCat.{u₁}) (K : SmallCat.{u₂})
        (E : CatFunctor (ProdCat A K) (CatCat.{u})),
      IsCoCartesianFibration (Grothendieck.proj (CurriedGrothendieck E)) ∧
      IsCoCartesianFibration (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) ∧
      (∃ Φ : CoCartIso (Grothendieck.proj (CurriedGrothendieck E))
               (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)),
        CatFunctor.comp (CatFunctor.comp (ProdCat.snd A K) (Grothendieck.proj E)) Φ.toFun =
          iteratedProjK E) ∧
      (∀ {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q),
        IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
          K.IsIso α.1.2 ∧ (E.obj q.1).IsIso α.2)) ∧
    -- (2) Direct answer to MO 504671: ∫ P_K ≅ ∫ ev_K as coCartesian fibrations over Fun(K, Cat)
    (∀ (K : SmallCat.{u}),
      IsCoCartesianFibration (Grothendieck.proj (UnstraightenFunctor K)) ∧
      IsCoCartesianFibration
        (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
          (Grothendieck.proj (EvalFunctor K))) ∧
      (∃ Φ : CoCartIso (Grothendieck.proj (UnstraightenFunctor K))
               (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
                 (Grothendieck.proj (EvalFunctor K))),
        CatFunctor.comp
          (CatFunctor.comp (ProdCat.snd (FunCat K (CatCat.{u})) K)
            (Grothendieck.proj (EvalFunctor K)))
          Φ.toFun = unstraightenProjK K) ∧
      (∀ (F : (FunCat K (CatCat.{u})).Obj),
        Nonempty (CatIso (FiberCat (Grothendieck.proj (UnstraightenFunctor K)) F)
          (Grothendieck F)) ∧
        Nonempty (CatIso
          (FiberCat
            (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
              (Grothendieck.proj (EvalFunctor K))) F)
          (Grothendieck F)))) ∧
    -- (3) Composition of coCartesian fibrations & exact characterization in ∫_B F
    ((∀ {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
        (p : CatFunctor E D) (q : CatFunctor D B),
        IsCoCartesianFibration p → IsCoCartesianFibration q →
        IsCoCartesianFibration (CatFunctor.comp q p)) ∧
     (∀ {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
        {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q),
        IsCoCartesian (Grothendieck.proj F) α ↔ (F.obj q.1).IsIso α.2)) ∧
    -- (4) Non-degenerate concrete instance over WalkingArrow
    (∃ (p q₁ q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj)
        (φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁)
        (φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂),
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₁ ∧
      IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₁ ∧
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₂ ∧
      ¬ IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₂) := by
  sorry

end OMA.S_mo_504671
