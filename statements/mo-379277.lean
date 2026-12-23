import Mathlib.Init

/-!
# Classifying space induces an equivalence of categories between `PBun_G(M)` and `Π(M, BG)` (MO 379277)

For a discrete (in particular, finite) group `G` and a space `M` represented by its fundamental
groupoid `M` (as `BG = K(G, 1)` is a 1-type, the fundamental groupoid `Π(M, BG)` of the mapping
space `Map(M, BG)` is modeled by the functor groupoid `Fun(Π₁(M), BG)`, and `PBun_G(M)` is
modeled by the groupoid of principal `G`-bundles / `G`-torsor local systems over `Π₁(M)`).

We formalize and state:
1. **Groupoid equivalence criterion**: A functor `F : C → D` between groupoids is an equivalence
   of categories (fully faithful and essentially surjective) if and only if it induces a bijection
   on isomorphism classes `π₀(C) → π₀(D)` and a bijection on automorphism groups
   `Aut_C(X) → Aut_D(F X)` for every object `X : C`.
2. **Equivalence `Π(M, BG) ≃ PBun_G(M)`**: Pulling back the universal principal `G`-bundle along
   classifying functors yields a functor `pullbackFunctor G M : MapGrpoid G M → PBunGrpoid G M`
   which is an equivalence of groupoids (and hence induces bijections on both `π₀` and every
   automorphism group `Aut(f) → Aut(f* EG)`).
3. **Monodromy centralizer identification**: When `M` is connected with basepoint `x₀`, the
   automorphism group of `f* EG` in `PBun_G(M)` is in bijection with the centralizer in `G` of
   the monodromy image `{ f(γ) | γ : π₁(M, x₀) }`.
-/

namespace OMA.S_mo_379277

universe u v

/-- A group `(G, 1, *, ⁻¹)`. -/
structure Grp where
  Carrier : Type u
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- A small groupoid (all morphisms are invertible). -/
structure Groupoid where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  inv : {X Y : Obj} → Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {X Y} (f : Hom X Y), comp (inv f) f = id Y
  comp_inv : ∀ {X Y} (f : Hom X Y), comp f (inv f) = id X

/-- A functor between groupoids. -/
structure GrpoidFunctor (C : Groupoid.{u}) (D : Groupoid.{v}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Bijectivity of a function between types. -/
def Bijective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  (∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) ∧ (∀ b, ∃ a, f a = b)

/-- A functor between groupoids is an equivalence of categories if it is fully faithful
    and essentially surjective. -/
def IsEquivFunctor {C : Groupoid.{u}} {D : Groupoid.{v}}
    (F : GrpoidFunctor C D) : Prop :=
  (∀ X Y (g : D.Hom (F.obj X) (F.obj Y)),
    ∃ f : C.Hom X Y, F.map f = g ∧ ∀ f' : C.Hom X Y, F.map f' = g → f' = f) ∧
  (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (D.Hom (F.obj X) Y))

/-- Connectedness relation (existence of an isomorphism) in a groupoid. -/
def IsoRel (C : Groupoid.{u}) (X Y : C.Obj) : Prop :=
  Nonempty (C.Hom X Y)

/-- Set of isomorphism classes (connected components) `π₀(C)` of a groupoid `C`. -/
def Pi0 (C : Groupoid.{u}) : Type u :=
  Quot (IsoRel C)

/-- The map `π₀(C) → π₀(D)` induced by a groupoid functor `F : C → D`. -/
def pi0Map {C : Groupoid.{u}} {D : Groupoid.{v}}
    (F : GrpoidFunctor C D) : Pi0 C → Pi0 D :=
  Quot.lift (fun X => Quot.mk (IsoRel D) (F.obj X))
    (fun _ _ ⟨f⟩ => Quot.sound ⟨F.map f⟩)

/-- A classifying functor `M → BG` (modeling a map `M → BG` on the fundamental groupoid). -/
structure ClassifyingFun (G : Grp.{u}) (M : Groupoid.{u}) where
  map : {x y : M.Obj} → M.Hom x y → G.Carrier
  map_id : ∀ x, map (M.id x) = G.one
  map_comp : ∀ {x y z} (γ₁ : M.Hom x y) (γ₂ : M.Hom y z),
    map (M.comp γ₁ γ₂) = G.mul (map γ₂) (map γ₁)

/-- A natural transformation between classifying functors `f, f' : M → BG`
    (modeling a homotopy class of homotopies `M × I → BG` from `f` to `f'`). -/
structure ClassifyingHom {G : Grp.{u}} {M : Groupoid.{u}}
    (f f' : ClassifyingFun G M) where
  atObj : M.Obj → G.Carrier
  nat : ∀ {x y} (γ : M.Hom x y),
    G.mul (atObj y) (f.map γ) = G.mul (f'.map γ) (atObj x)

/-- The functor groupoid `Π(M, BG) = Fun(M, BG)`. -/
def MapGrpoid (G : Grp.{u}) (M : Groupoid.{u}) : Groupoid.{u} where
  Obj := ClassifyingFun G M
  Hom := ClassifyingHom
  id f :=
    { atObj := fun _ => G.one
      nat := fun γ => by rw [G.one_mul, G.mul_one] }
  comp η θ :=
    { atObj := fun x => G.mul (θ.atObj x) (η.atObj x)
      nat := fun γ => by
        rw [G.mul_assoc, η.nat γ, ← G.mul_assoc, θ.nat γ, G.mul_assoc] }
  inv {f f'} η :=
    { atObj := fun x => G.inv (η.atObj x)
      nat := fun {x y} γ => by
        have h := η.nat γ
        have h1 : G.mul (G.inv (η.atObj y)) (G.mul (η.atObj y) (f.map γ)) =
            G.mul (G.inv (η.atObj y)) (G.mul (f'.map γ) (η.atObj x)) :=
          congrArg (G.mul (G.inv (η.atObj y))) h
        rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
        have h2 : G.mul (f.map γ) (G.inv (η.atObj x)) =
            G.mul (G.mul (G.inv (η.atObj y)) (G.mul (f'.map γ) (η.atObj x)))
              (G.inv (η.atObj x)) :=
          congrArg (fun z => G.mul z (G.inv (η.atObj x))) h1
        rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one] at h2
        exact h2.symm }
  id_comp η := by
    cases η with | mk a h =>
    have ha : (fun x => G.mul (a x) G.one) = a := funext fun x => G.mul_one (a x)
    simp only [ha]
  comp_id η := by
    cases η with | mk a h =>
    have ha : (fun x => G.mul G.one (a x)) = a := funext fun x => G.one_mul (a x)
    simp only [ha]
  comp_assoc η θ κ := by
    have ha : (fun x => G.mul (κ.atObj x) (G.mul (θ.atObj x) (η.atObj x))) =
        (fun x => G.mul (G.mul (κ.atObj x) (θ.atObj x)) (η.atObj x)) :=
      funext fun x => (G.mul_assoc _ _ _).symm
    simp only [ha]
  inv_comp η := by
    have ha : (fun x => G.mul (η.atObj x) (G.inv (η.atObj x))) = (fun _ => G.one) :=
      funext fun x => G.mul_inv_cancel (η.atObj x)
    simp only [ha]
  comp_inv η := by
    have ha : (fun x => G.mul (G.inv (η.atObj x)) (η.atObj x)) = (fun _ => G.one) :=
      funext fun x => G.inv_mul_cancel (η.atObj x)
    simp only [ha]

/-- A right `G`-torsor (fiber of a principal `G`-bundle). -/
structure GTorsor (G : Grp.{u}) where
  Carrier : Type u
  act : Carrier → G.Carrier → Carrier
  act_one : ∀ p, act p G.one = p
  act_mul : ∀ p g h, act (act p g) h = act p (G.mul g h)
  nonempty : Nonempty Carrier
  free_trans : ∀ p q : Carrier, ∃ g : G.Carrier, act p g = q ∧ ∀ g', act p g' = q → g' = g

/-- A principal `G`-bundle over a groupoid `M` (a local system of right `G`-torsors). -/
structure PBun (G : Grp.{u}) (M : Groupoid.{u}) where
  fiber : M.Obj → GTorsor G
  trans : {x y : M.Obj} → M.Hom x y → (fiber x).Carrier → (fiber y).Carrier
  trans_id : ∀ x p, trans (M.id x) p = p
  trans_comp : ∀ {x y z} (γ₁ : M.Hom x y) (γ₂ : M.Hom y z) p,
    trans (M.comp γ₁ γ₂) p = trans γ₂ (trans γ₁ p)
  trans_act : ∀ {x y} (γ : M.Hom x y) p g,
    trans γ ((fiber x).act p g) = (fiber y).act (trans γ p) g

/-- A `G`-equivariant bundle morphism over `M`. -/
structure PBunHom {G : Grp.{u}} {M : Groupoid.{u}} (P Q : PBun G M) where
  map : (x : M.Obj) → (P.fiber x).Carrier → (Q.fiber x).Carrier
  equivar : ∀ x p g, map x ((P.fiber x).act p g) = (Q.fiber x).act (map x p) g
  comm_trans : ∀ {x y} (γ : M.Hom x y) p, map y (P.trans γ p) = Q.trans γ (map x p)

/-- An isomorphism of principal `G`-bundles over `M`. -/
structure PBunIso {G : Grp.{u}} {M : Groupoid.{u}} (P Q : PBun G M) where
  toFun : PBunHom P Q
  invFun : PBunHom Q P
  left_inv : ∀ x p, invFun.map x (toFun.map x p) = p
  right_inv : ∀ x q, toFun.map x (invFun.map x q) = q

/-- The groupoid `PBun_G(M)` of principal `G`-bundles and bundle isomorphisms over `M`. -/
def PBunGrpoid (G : Grp.{u}) (M : Groupoid.{u}) : Groupoid.{u + 1} where
  Obj := PBun G M
  Hom P Q := ULift.{u + 1} (PBunIso P Q)
  id P := ULift.up
    { toFun :=
        { map := fun _ p => p
          equivar := fun _ _ _ => rfl
          comm_trans := fun _ _ => rfl }
      invFun :=
        { map := fun _ p => p
          equivar := fun _ _ _ => rfl
          comm_trans := fun _ _ => rfl }
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl }
  comp φ ψ := ULift.up
    { toFun :=
        { map := fun x p => ψ.down.toFun.map x (φ.down.toFun.map x p)
          equivar := fun x p g => by rw [φ.down.toFun.equivar, ψ.down.toFun.equivar]
          comm_trans := fun γ p => by rw [φ.down.toFun.comm_trans, ψ.down.toFun.comm_trans] }
      invFun :=
        { map := fun x r => φ.down.invFun.map x (ψ.down.invFun.map x r)
          equivar := fun x r g => by rw [ψ.down.invFun.equivar, φ.down.invFun.equivar]
          comm_trans := fun γ r => by rw [ψ.down.invFun.comm_trans, φ.down.invFun.comm_trans] }
      left_inv := fun x p =>
        Eq.trans (congrArg (φ.down.invFun.map x) (ψ.down.left_inv x (φ.down.toFun.map x p)))
          (φ.down.left_inv x p)
      right_inv := fun x r =>
        Eq.trans (congrArg (ψ.down.toFun.map x) (φ.down.right_inv x (ψ.down.invFun.map x r)))
          (ψ.down.right_inv x r) }
  inv φ := ULift.up
    { toFun := φ.down.invFun
      invFun := φ.down.toFun
      left_inv := φ.down.right_inv
      right_inv := φ.down.left_inv }
  id_comp φ := by cases φ with | up f => cases f; rfl
  comp_id φ := by cases φ with | up f => cases f; rfl
  comp_assoc _ _ _ := rfl
  inv_comp φ := by
    apply congrArg ULift.up
    have h : (fun x q => φ.down.toFun.map x (φ.down.invFun.map x q)) = (fun _ q => q) :=
      funext fun x => funext fun q => φ.down.right_inv x q
    show PBunIso.mk _ _ _ _ = PBunIso.mk _ _ _ _
    congr 1
    · congr 1
    · congr 1
  comp_inv φ := by
    apply congrArg ULift.up
    have h : (fun x p => φ.down.invFun.map x (φ.down.toFun.map x p)) = (fun _ p => p) :=
      funext fun x => funext fun p => φ.down.left_inv x p
    show PBunIso.mk _ _ _ _ = PBunIso.mk _ _ _ _
    congr 1
    · congr 1
    · congr 1

/-- The trivial right `G`-torsor `G` acting on itself by right multiplication. -/
def selfTorsor (G : Grp.{u}) : GTorsor G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.mul_one
  act_mul := G.mul_assoc
  nonempty := ⟨G.one⟩
  free_trans p q :=
    ⟨G.mul (G.inv p) q,
     by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul],
     fun g' hg' => by
       have h1 := congrArg (G.mul (G.inv p)) hg'
       rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
       exact h1⟩

/-- The pullback principal `G`-bundle `f* EG` associated to a classifying functor `f : M → BG`. -/
def pullbackPBun {G : Grp.{u}} {M : Groupoid.{u}} (f : ClassifyingFun G M) : PBun G M where
  fiber _ := selfTorsor G
  trans γ g := G.mul (f.map γ) g
  trans_id x g :=
    Eq.trans (congrArg (fun z => G.mul z g) (f.map_id x)) (G.one_mul g)
  trans_comp γ₁ γ₂ g :=
    Eq.trans (congrArg (fun z => G.mul z g) (f.map_comp γ₁ γ₂))
      (G.mul_assoc (f.map γ₂) (f.map γ₁) g)
  trans_act γ p g := (G.mul_assoc (f.map γ) p g).symm

/-- The pullback functor `Π(M, BG) → PBun_G(M)` sending `f` to `f* EG` and a homotopy `η : f ⇒ f'`
    to the bundle isomorphism `(x, g) ↦ (x, η(x) * g)`. -/
def pullbackFunctor (G : Grp.{u}) (M : Groupoid.{u}) :
    GrpoidFunctor (MapGrpoid G M) (PBunGrpoid G M) where
  obj := pullbackPBun
  map {f f'} η := ULift.up
    { toFun :=
        { map := fun x g => G.mul (η.atObj x) g
          equivar := fun x p g => (G.mul_assoc (η.atObj x) p g).symm
          comm_trans := fun {x y} γ p =>
            Eq.trans (G.mul_assoc (η.atObj y) (f.map γ) p).symm
              (Eq.trans (congrArg (fun z => G.mul z p) (η.nat γ))
                (G.mul_assoc (f'.map γ) (η.atObj x) p)) }
      invFun :=
        { map := fun x g => G.mul (G.inv (η.atObj x)) g
          equivar := fun x p g => (G.mul_assoc (G.inv (η.atObj x)) p g).symm
          comm_trans := fun {x y} γ p =>
            Eq.trans (G.mul_assoc (G.inv (η.atObj y)) (f'.map γ) p).symm
              (Eq.trans (congrArg (fun z => G.mul z p) (((MapGrpoid G M).inv η).nat γ))
                (G.mul_assoc (f.map γ) (G.inv (η.atObj x)) p)) }
      left_inv := fun x g =>
        Eq.trans (G.mul_assoc (G.inv (η.atObj x)) (η.atObj x) g).symm
          (Eq.trans (congrArg (fun z => G.mul z g) (G.inv_mul_cancel (η.atObj x)))
            (G.one_mul g))
      right_inv := fun x g =>
        Eq.trans (G.mul_assoc (η.atObj x) (G.inv (η.atObj x)) g).symm
          (Eq.trans (congrArg (fun z => G.mul z g) (G.mul_inv_cancel (η.atObj x)))
            (G.one_mul g)) }
  map_id f := by
    apply congrArg ULift.up
    have h1 : (fun (_ : M.Obj) (g : G.Carrier) => G.mul G.one g) = (fun _ g => g) :=
      funext fun _ => funext fun g => G.one_mul g
    have h2 : (fun (_ : M.Obj) (g : G.Carrier) => G.mul (G.inv G.one) g) = (fun _ g => g) :=
      funext fun _ => funext fun g =>
        have hi : G.inv G.one = G.one :=
          Eq.trans (G.one_mul (G.inv G.one)).symm (G.mul_inv_cancel G.one)
        Eq.trans (congrArg (fun z => G.mul z g) hi) (G.one_mul g)
    show PBunIso.mk _ _ _ _ = PBunIso.mk _ _ _ _
    congr 1
    · congr 1
    · congr 1
  map_comp {f f' f''} η θ := by
    apply congrArg ULift.up
    have h1 : (fun (x : M.Obj) (g : G.Carrier) => G.mul (G.mul (θ.atObj x) (η.atObj x)) g) =
        (fun x g => G.mul (θ.atObj x) (G.mul (η.atObj x) g)) :=
      funext fun x => funext fun g => G.mul_assoc (θ.atObj x) (η.atObj x) g
    have h2 : (fun (x : M.Obj) (g : G.Carrier) =>
          G.mul (G.inv (G.mul (θ.atObj x) (η.atObj x))) g) =
        (fun x g => G.mul (G.inv (η.atObj x)) (G.mul (G.inv (θ.atObj x)) g)) :=
      funext fun x => funext fun g => by
        have hinv : G.inv (G.mul (θ.atObj x) (η.atObj x)) =
            G.mul (G.inv (η.atObj x)) (G.inv (θ.atObj x)) := by
          have ha : G.mul (G.mul (G.inv (η.atObj x)) (G.inv (θ.atObj x)))
              (G.mul (θ.atObj x) (η.atObj x)) = G.one := by
            rw [G.mul_assoc, ← G.mul_assoc (G.inv (θ.atObj x)), G.inv_mul_cancel,
                G.one_mul, G.inv_mul_cancel]
          have hb := congrArg (fun z => G.mul z (G.inv (G.mul (θ.atObj x) (η.atObj x)))) ha
          rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.one_mul] at hb
          exact hb.symm
        exact Eq.trans (congrArg (fun z => G.mul z g) hinv)
          (G.mul_assoc (G.inv (η.atObj x)) (G.inv (θ.atObj x)) g)
    show PBunIso.mk _ _ _ _ = PBunIso.mk _ _ _ _
    congr 1
    · congr 1
    · congr 1

/-- The centralizer in `G` of the monodromy image of `f : M → BG` at a basepoint `x₀ : M.Obj`. -/
def MonodromyCentralizer {G : Grp.{u}} {M : Groupoid.{u}}
    (f : ClassifyingFun G M) (x₀ : M.Obj) : Type u :=
  { g : G.Carrier // ∀ γ : M.Hom x₀ x₀, G.mul g (f.map γ) = G.mul (f.map γ) g }

/-- Main theorem (MO 379277):
    1. A functor `F : C → D` between groupoids is an equivalence of categories iff it induces
       a bijection on `π₀` and a bijection on `Aut(X)` for every `X : C.Obj`.
    2. For any group `G` and groupoid `M`, the classifying pullback functor
       `pullbackFunctor G M : Π(M, BG) → PBun_G(M)` is an equivalence of categories (and thus
       induces bijections on both isomorphism classes and automorphism groups).
    3. If `M` is connected with basepoint `x₀`, then for every `f : Π(M, BG)`, the automorphism
       group `Aut_{PBun_G(M)}(f* EG)` is in bijection with the monodromy centralizer
       `MonodromyCentralizer f x₀`. -/
theorem main :
    (∀ (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D),
      IsEquivFunctor F ↔
        (Bijective (pi0Map F) ∧
          ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α))) ∧
    (∀ (G : Grp.{u}) (M : Groupoid.{u}),
      IsEquivFunctor (pullbackFunctor G M)) ∧
    (∀ (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj),
      (∀ x y : M.Obj, Nonempty (M.Hom x y)) →
      ∀ (f : ClassifyingFun G M),
        ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
            MonodromyCentralizer f x₀,
          Bijective e) := by
  sorry

end OMA.S_mo_379277
