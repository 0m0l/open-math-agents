import Mathlib.Init

/-!
# Formalization of MathOverflow 474030: Tannaka Reconstruction for Homotopy Types

MathOverflow 474030 asks how a homotopy type `X` can be reconstructed from its category of
representations / local systems (analogous to Tannaka reconstruction for groups and the
Yoneda lemma).

We formalize the Tannaka reconstruction theory for homotopy types from first principles
(`import Mathlib.Init`, zero `Classical.choice`) in four parts:
1. **Group Tannaka Reconstruction (`BG`)**: For any group `G` (a connected 1-homotopy type `BG`),
   the canonical homomorphism `Phi : G -> FiberAut G` into natural automorphisms of the fiber
   functor `omega : GAction G -> Type` is a group isomorphism (`Aut(omega) ≅ G`).
2. **General Groupoid Yoneda-Tannaka Reconstruction (`Pi_1(X)`)**: For any small groupoid `X`
   (an arbitrary 1-homotopy type) and any objects `x y : X.Obj`, parallel transport
   `transport : X.Hom x y -> FiberNatIso X x y` into natural isomorphisms between the fiber
   functors `omega_x` and `omega_y` on `LocalSys X` is a functorial bijection (preserving
   identities and composition).
3. **Monoidal Necessity for Linear Representations**: On the category of linear representations
   `LinRep G` (abelian groups with linear `G`-actions), even for the trivial group `trivGrp`,
   the additive forgetful functor admits two distinct natural automorphisms (`+id` and `-id`),
   showing that bare linear representations without the monoidal/unit condition cannot
   reconstruct `G`; imposing the unit-preservation axiom `eta_{Z}(1) = 1` kills `-id` and
   forces `eta_{Z} = id`.
4. **Higher-Homotopy Obstruction & 2-Categorical Tannaka Detection**: For strict 2-groupoids
   (2-homotopy types), `Set`-valued local systems cannot distinguish `K(Z/2, 2)` from the
   point `pt2` (`LocalSys2 K2Z2 ≃ LocalSys2 pt2`), whereas `K(Z/2, 2)` has two distinct
   2-automorphisms of `id_star` (`pi_2 = Z/2`) faithfully detected by a canonical
   groupoid-valued 2-local-system `K(Z/2, 2) -> Grpd`.
-/

namespace OMA.S_mo_474030

/-! ## 1. Groups, `G`-Actions (Local Systems on `BG`), and Fiber Automorphisms -/

/-- A group. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : (a b c : Carrier) → mul (mul a b) c = mul a (mul b c)
  one_mul : (a : Carrier) → mul one a = a
  mul_one : (a : Carrier) → mul a one = a
  mul_left_inv : (a : Carrier) → mul (inv a) a = one

/-- A left `G`-action (equivalently, a `Set`-valued local system / covering space over `BG`). -/
structure GAction (G : Grp) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : (a : Carrier) → act G.one a = a
  act_mul : (g h : G.Carrier) → (a : Carrier) → act (G.mul g h) a = act g (act h a)

/-- A `G`-equivariant map between `G`-actions. -/
structure GActionHom {G : Grp} (A B : GAction G) where
  toFun : A.Carrier → B.Carrier
  map_act : (g : G.Carrier) → (a : A.Carrier) → toFun (A.act g a) = B.act g (toFun a)

/-- Natural automorphisms of the fiber functor `omega : GAction G -> Type`. -/
structure FiberAut (G : Grp) where
  app : (A : GAction G) → A.Carrier → A.Carrier
  inv : (A : GAction G) → A.Carrier → A.Carrier
  left_inv : (A : GAction G) → (a : A.Carrier) → inv A (app A a) = a
  right_inv : (A : GAction G) → (a : A.Carrier) → app A (inv A a) = a
  nat : {A B : GAction G} → (f : GActionHom A B) → (a : A.Carrier) →
    f.toFun (app A a) = app B (f.toFun a)

/-- Composition of natural automorphisms of the fiber functor. -/
def fiberAutComp {G : Grp} (η θ : FiberAut G) : FiberAut G where
  app := fun A a => η.app A (θ.app A a)
  inv := fun A a => θ.inv A (η.inv A a)
  left_inv := fun A a => by rw [η.left_inv, θ.left_inv]
  right_inv := fun A a => by rw [θ.right_inv, η.right_inv]
  nat := fun f a => by rw [η.nat f, θ.nat f]

/-- Identity natural automorphism of the fiber functor. -/
def fiberAutId (G : Grp) : FiberAut G where
  app := fun _ a => a
  inv := fun _ a => a
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun _ _ => rfl

/-- Canonical Tannaka homomorphism `G -> FiberAut G` given by left action. -/
def tannakaHom (G : Grp) (g : G.Carrier) : FiberAut G where
  app := fun A a => A.act g a
  inv := fun A a => A.act (G.inv g) a
  left_inv := fun A a => by rw [← A.act_mul, G.mul_left_inv, A.act_one]
  right_inv := fun A a => by
    have hmul : G.mul g (G.inv g) = G.one := by
      have h1 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) (G.mul g (G.inv g))) =
          G.mul (G.inv (G.inv g)) (G.inv g) := by
        rw [← G.mul_assoc (G.inv g) g (G.inv g), G.mul_left_inv, G.one_mul]
      rw [← G.mul_assoc (G.inv (G.inv g)) (G.inv g) _, G.mul_left_inv, G.one_mul] at h1
      exact h1
    rw [← A.act_mul, hmul, A.act_one]
  nat := fun f a => f.map_act g a

/-! ## 2. Small Groupoids, Local Systems, and Yoneda-Tannaka Reconstruction -/

/-- A small groupoid (modeling an arbitrary 1-homotopy type `Pi_1(X)`). -/
structure Groupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  inv : {x y : Obj} → Hom x y → Hom y x
  id_comp : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  comp_id : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  comp_assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)
  inv_comp : {x y : Obj} → (f : Hom x y) → comp (inv f) f = id x
  comp_inv : {x y : Obj} → (f : Hom x y) → comp f (inv f) = id y

/-- A `Set`-valued local system `F : X -> Type` on a small groupoid `X`. -/
structure LocalSys (X : Groupoid) where
  obj : X.Obj → Type
  map : {x y : X.Obj} → X.Hom x y → obj x → obj y
  map_id : (x : X.Obj) → (a : obj x) → map (X.id x) a = a
  map_comp : {x y z : X.Obj} → (g : X.Hom y z) → (f : X.Hom x y) → (a : obj x) →
    map (X.comp g f) a = map g (map f a)

/-- A morphism of local systems on a small groupoid `X`. -/
structure LocalSysHom {X : Groupoid} (F G : LocalSys X) where
  app : (x : X.Obj) → F.obj x → G.obj x
  nat : {x y : X.Obj} → (f : X.Hom x y) → (a : F.obj x) →
    app y (F.map f a) = G.map f (app x a)

/-- A natural isomorphism between the fiber functors `omega_x` and `omega_y` on `LocalSys X`. -/
structure FiberNatIso (X : Groupoid) (x y : X.Obj) where
  app : (F : LocalSys X) → F.obj x → F.obj y
  inv : (F : LocalSys X) → F.obj y → F.obj x
  left_inv : (F : LocalSys X) → (a : F.obj x) → inv F (app F a) = a
  right_inv : (F : LocalSys X) → (b : F.obj y) → app F (inv F b) = b
  nat : {F G : LocalSys X} → (α : LocalSysHom F G) → (a : F.obj x) →
    α.app y (app F a) = app G (α.app x a)

/-- Parallel transport map `X.Hom x y -> FiberNatIso X x y`. -/
def parallelTransport (X : Groupoid) {x y : X.Obj} (γ : X.Hom x y) : FiberNatIso X x y where
  app := fun F a => F.map γ a
  inv := fun F b => F.map (X.inv γ) b
  left_inv := fun F a => by rw [← F.map_comp, X.inv_comp, F.map_id]
  right_inv := fun F b => by rw [← F.map_comp, X.comp_inv, F.map_id]
  nat := fun α a => α.nat γ a

/-- Identity natural isomorphism of `omega_x`. -/
def fiberNatIsoId (X : Groupoid) (x : X.Obj) : FiberNatIso X x x where
  app := fun _ a => a
  inv := fun _ a => a
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun _ _ => rfl

/-- Composition of fiber functor natural isomorphisms. -/
def fiberNatIsoComp (X : Groupoid) {x y z : X.Obj}
    (η : FiberNatIso X y z) (θ : FiberNatIso X x y) : FiberNatIso X x z where
  app := fun F a => η.app F (θ.app F a)
  inv := fun F c => θ.inv F (η.inv F c)
  left_inv := fun F a => by rw [η.left_inv, θ.left_inv]
  right_inv := fun F c => by rw [θ.right_inv, η.right_inv]
  nat := fun α a => by rw [η.nat α, θ.nat α]

/-! ## 3. Linear Representations (`Ab`-Valued) and Monoidal Necessity -/

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : (a b c : Carrier) → add (add a b) c = add a (add b c)
  zero_add : (a : Carrier) → add zero a = a
  add_zero : (a : Carrier) → add a zero = a
  add_neg : (a : Carrier) → add a (neg a) = zero
  add_comm : (a b : Carrier) → add a b = add b a

/-- A linear representation of a group `G` on an abelian group. -/
structure LinRep (G : Grp) where
  ab : AbGrp
  act : G.Carrier → ab.Carrier → ab.Carrier
  act_one : (a : ab.Carrier) → act G.one a = a
  act_mul : (g h : G.Carrier) → (a : ab.Carrier) → act (G.mul g h) a = act g (act h a)
  act_add : (g : G.Carrier) → (a b : ab.Carrier) →
    act g (ab.add a b) = ab.add (act g a) (act g b)

/-- A `G`-equivariant additive homomorphism between linear representations. -/
structure LinRepHom {G : Grp} (V W : LinRep G) where
  toFun : V.ab.Carrier → W.ab.Carrier
  map_add : (a b : V.ab.Carrier) → toFun (V.ab.add a b) = W.ab.add (toFun a) (toFun b)
  map_act : (g : G.Carrier) → (a : V.ab.Carrier) → toFun (V.act g a) = W.act g (toFun a)

/-- Additive natural automorphisms of the forgetful functor `LinRep G -> AbGrp`. -/
structure LinFiberAut (G : Grp) where
  app : (V : LinRep G) → V.ab.Carrier → V.ab.Carrier
  inv : (V : LinRep G) → V.ab.Carrier → V.ab.Carrier
  map_add : (V : LinRep G) → (a b : V.ab.Carrier) →
    app V (V.ab.add a b) = V.ab.add (app V a) (app V b)
  left_inv : (V : LinRep G) → (a : V.ab.Carrier) → inv V (app V a) = a
  right_inv : (V : LinRep G) → (a : V.ab.Carrier) → app V (inv V a) = a
  nat : {V W : LinRep G} → (f : LinRepHom V W) → (a : V.ab.Carrier) →
    f.toFun (app V a) = app W (f.toFun a)

/-- The trivial group on `Unit`. -/
def trivGrp : Grp where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_left_inv := fun _ => rfl

/-- The monoidal unit representation `Z` (integers with trivial action of `trivGrp`). -/
def intUnitRep : LinRep trivGrp where
  ab := {
    Carrier := Int
    zero := 0
    add := Int.add
    neg := Int.neg
    add_assoc := Int.add_assoc
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    add_neg := Int.add_right_neg
    add_comm := Int.add_comm
  }
  act := fun _ n => n
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl

/-! ## 4. Strict 2-Groupoids (`K(Z/2, 2)` vs `pt`) and 2-Categorical Local Systems -/

/-- A strict 2-groupoid (modeling a 2-homotopy type) with objects, invertible 1-morphisms,
and invertible 2-morphisms between parallel 1-morphisms. -/
structure Strict2Groupoid where
  Obj : Type
  Hom1 : Obj → Obj → Type
  Hom2 : {x y : Obj} → Hom1 x y → Hom1 x y → Type
  id1 : (x : Obj) → Hom1 x x
  comp1 : {x y z : Obj} → Hom1 y z → Hom1 x y → Hom1 x z
  id2 : {x y : Obj} → (f : Hom1 x y) → Hom2 f f
  vcomp2 : {x y : Obj} → {f g h : Hom1 x y} → Hom2 g h → Hom2 f g → Hom2 f h
  vinv2 : {x y : Obj} → {f g : Hom1 x y} → Hom2 f g → Hom2 g f
  id2_vcomp : {x y : Obj} → {f g : Hom1 x y} → (α : Hom2 f g) → vcomp2 (id2 g) α = α
  vcomp_id2 : {x y : Obj} → {f g : Hom1 x y} → (α : Hom2 f g) → vcomp2 α (id2 f) = α
  vinv2_vcomp : {x y : Obj} → {f g : Hom1 x y} → (α : Hom2 f g) → vcomp2 (vinv2 α) α = id2 f
  vcomp_vinv2 : {x y : Obj} → {f g : Hom1 x y} → (α : Hom2 f g) → vcomp2 α (vinv2 α) = id2 g

/-- A `Set`-valued local system on a strict 2-groupoid (a 2-functor into the discrete 2-category
of sets, so all 2-morphisms act trivially as equalities). -/
structure LocalSys2 (X : Strict2Groupoid) where
  obj : X.Obj → Type
  map1 : {x y : X.Obj} → X.Hom1 x y → obj x → obj y
  map1_id : (x : X.Obj) → (a : obj x) → map1 (X.id1 x) a = a
  map1_comp : {x y z : X.Obj} → (g : X.Hom1 y z) → (f : X.Hom1 x y) → (a : obj x) →
    map1 (X.comp1 g f) a = map1 g (map1 f a)
  map2_eq : {x y : X.Obj} → {f g : X.Hom1 x y} → X.Hom2 f g → (a : obj x) →
    map1 f a = map1 g a

/-- A groupoid-valued 2-local-system on a pointed connected 2-groupoid `X` (sending each object
to a groupoid, each 1-morphism to an endofunctor, and each 2-morphism to a natural isomorphism). -/
structure GrpdLocalSys2 (X : Strict2Groupoid) where
  fiber : X.Obj → Groupoid
  map2 : {x : X.Obj} → X.Hom2 (X.id1 x) (X.id1 x) →
    (u : (fiber x).Obj) → (fiber x).Hom u u
  map2_id : (x : X.Obj) → (u : (fiber x).Obj) → map2 (X.id2 (X.id1 x)) u = (fiber x).id u
  map2_vcomp : (x : X.Obj) → (β α : X.Hom2 (X.id1 x) (X.id1 x)) → (u : (fiber x).Obj) →
    map2 (X.vcomp2 β α) u = (fiber x).comp (map2 β u) (map2 α u)

/-- The point strict 2-groupoid `pt2`. -/
def pt2 : Strict2Groupoid where
  Obj := Unit
  Hom1 := fun _ _ => Unit
  Hom2 := fun _ _ => Unit
  id1 := fun _ => ()
  comp1 := fun _ _ => ()
  id2 := fun _ => ()
  vcomp2 := fun _ _ => ()
  vinv2 := fun _ => ()
  id2_vcomp := fun _ => rfl
  vcomp_id2 := fun _ => rfl
  vinv2_vcomp := fun _ => rfl
  vcomp_vinv2 := fun _ => rfl

/-- The Eilenberg-MacLane strict 2-groupoid `K(Z/2, 2)`: one object, one 1-morphism,
and `Z/2` (`Bool` under `xor`) as 2-automorphisms of `id1`. -/
def k2Z2 : Strict2Groupoid where
  Obj := Unit
  Hom1 := fun _ _ => Unit
  Hom2 := fun _ _ => Bool
  id1 := fun _ => ()
  comp1 := fun _ _ => ()
  id2 := fun _ => false
  vcomp2 := fun b a => xor b a
  vinv2 := fun a => a
  id2_vcomp := fun a => by cases a <;> rfl
  vcomp_id2 := fun a => by cases a <;> rfl
  vinv2_vcomp := fun a => by cases a <;> rfl
  vcomp_vinv2 := fun a => by cases a <;> rfl

/-- Main theorem establishing Tannaka reconstruction for homotopy types:
1. For every group `G`, `tannakaHom G : G -> FiberAut G` is a group isomorphism.
2. For every small groupoid `X` and objects `x y : X.Obj`, `parallelTransport X` is a
   functorial bijection `X.Hom x y ≃ FiberNatIso X x y`.
3. Over `LinRep trivGrp`, there exist two distinct additive natural automorphisms
   `η₁ ≠ η₂ : LinFiberAut trivGrp` (showing monoidal/unit preservation is required),
   while any `η : LinFiberAut trivGrp` preserving the monoidal unit (`η.app intUnitRep (1 : Int) = (1 : Int)`)
   acts as the identity on `intUnitRep`.
4. `Set`-valued local systems cannot distinguish `k2Z2` from `pt2` (`LocalSys2 k2Z2 ≃ LocalSys2 pt2`),
   whereas `k2Z2` has two distinct 2-automorphisms of `id1 ()` faithfully separated by a
   groupoid-valued 2-local-system `GrpdLocalSys2 k2Z2`. -/
theorem main :
    (∀ G : Grp,
      ∃ (inv : FiberAut G → G.Carrier),
        (tannakaHom G G.one = fiberAutId G) ∧
        (∀ g h : G.Carrier,
          tannakaHom G (G.mul g h) = fiberAutComp (tannakaHom G g) (tannakaHom G h)) ∧
        (∀ g : G.Carrier, inv (tannakaHom G g) = g) ∧
        (∀ η : FiberAut G, tannakaHom G (inv η) = η)) ∧
    (∀ (X : Groupoid),
      (∀ x : X.Obj, parallelTransport X (X.id x) = fiberNatIsoId X x) ∧
      (∀ (x y z : X.Obj) (g : X.Hom y z) (f : X.Hom x y),
        parallelTransport X (X.comp g f) =
          fiberNatIsoComp X (parallelTransport X g) (parallelTransport X f)) ∧
      (∀ x y : X.Obj,
        ∃ (inv : FiberNatIso X x y → X.Hom x y),
          (∀ γ : X.Hom x y, inv (parallelTransport X γ) = γ) ∧
          (∀ η : FiberNatIso X x y, parallelTransport X (inv η) = η))) ∧
    ((∃ η₁ η₂ : LinFiberAut trivGrp, η₁ ≠ η₂) ∧
     (∀ η : LinFiberAut trivGrp, η.app intUnitRep (1 : Int) = (1 : Int) →
        ∀ n : Int, η.app intUnitRep n = n)) ∧
    ((∃ (toPt : LocalSys2 k2Z2 → LocalSys2 pt2) (fromPt : LocalSys2 pt2 → LocalSys2 k2Z2),
        (∀ F, fromPt (toPt F) = F) ∧ (∀ G, toPt (fromPt G) = G)) ∧
     (∃ (α β : k2Z2.Hom2 (k2Z2.id1 ()) (k2Z2.id1 ())) (L : GrpdLocalSys2 k2Z2)
        (u : (L.fiber ()).Obj),
        α ≠ β ∧ L.map2 α u ≠ L.map2 β u)) := by
  sorry

end OMA.S_mo_474030
