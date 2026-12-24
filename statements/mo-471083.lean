import Mathlib.Logic.Basic

/-!
# Equivariant and Quasi-Coherent Sheaves of Vector Spaces on `BG` (`mo-471083`)

Let `k` be a field and `G` a group sheaf on a site `C`. The classifying stack
`BG = [pt / G]` is presented by the action-groupoid site `C ⋊ G` whose morphisms
`U → V` are pairs `(f : U → V, g ∈ G(U))` with composition
`(f₂, g₂) ∘ (f₁, g₁) = (f₂ ∘ f₁, G(f₁)(g₂) · g₁)` and covers pulled back from `C`.

This formalization establishes from first principles:
1. **Characterization of `Sh_Vect(BG)`**: The category `VectSheaf k (stackSite C G)` of
   sheaves of `k`-vector spaces on `C ⋊ G` is isomorphic to `EquivSheaf k C G`, the
   category of `G`-equivariant sheaves of `k`-vector spaces on `C` (sheaves `F` of
   `k`-vector spaces on `C` equipped with a natural `k`-linear action of the group
   sheaf `G`), via mutually inverse functors preserving identities and composition.
2. **Quasi-coherent embedding `QCoh(BG) ↪ Sh_Vect(BG)`**: Over any ringed site `(C, O)`
   of `k`-algebras, every finite-rank algebraic representation `ρ : G → GL_n(O)` induces
   a `G`-equivariant sheaf `Q(ρ)` on `C` with underlying sheaf `O^n` and `O`-linear
   `G`-action, functorially in representation morphisms.
3. **Strict separation `QCoh(BG) ⊊ Sh_Vect(BG)`**: For every field `k` with `1 + 1 ≠ 0`
   (including `ℂ`), there exist a ringed site `(C, O)` with terminal object `pt`
   (`O(pt) = k`), a group sheaf `G` on `C`, and two `G`-equivariant sheaves
   `E₀, E_τ : EquivSheaf k C G` (hence sheaves on `BG` via Part 1) outside the essential
   image of `QCoh(BG)`:
   - `E₀` is non-zero yet has vanishing global sections `E₀(pt) = 0`, and is not
     isomorphic in `EquivSheaf k C G` to any quasi-coherent sheaf `Q(ρ)`;
   - `E_τ` has underlying sheaf `O` itself (`E_τ.base.obj U = algVect k (O.obj U)`) with
     trivial `G(pt)`-action, yet its `G`-action is non-`O`-linear and `E_τ` is not
     isomorphic in `EquivSheaf k C G` to any quasi-coherent sheaf `Q(ρ)`.
-/

namespace OMA.S_mo_471083

/-- First-principles field structure. -/
structure KField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

/-- A `k`-vector space. -/
structure VectSpace (k : KField) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul k.one x = x
  mul_smul : ∀ a b x, smul (k.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (k.add a b) x = add (smul a x) (smul b x)

/-- A commutative `k`-algebra. -/
structure KAlg (k : KField) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  one_smul : ∀ x, smul k.one x = x
  mul_smul : ∀ a b x, smul (k.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (k.add a b) x = add (smul a x) (smul b x)
  smul_mul_assoc : ∀ a x y, mul (smul a x) y = smul a (mul x y)

/-- A field viewed as a commutative `k`-algebra over itself. -/
def selfKAlg (k : KField) : KAlg k where
  Carrier := k.Carrier
  zero := k.zero
  one := k.one
  add := k.add
  neg := k.neg
  mul := k.mul
  smul := k.mul
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_neg := k.add_neg
  add_comm := k.add_comm
  mul_assoc := k.mul_assoc
  one_mul := k.one_mul
  mul_comm := k.mul_comm
  left_distrib := k.left_distrib
  one_smul := k.one_mul
  mul_smul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul := fun a b x => by
    rw [k.mul_comm, k.left_distrib, k.mul_comm x a, k.mul_comm x b]
  smul_mul_assoc := k.mul_assoc

/-- Underlying `k`-vector space of a `k`-algebra. -/
def algVect (k : KField) (R : KAlg k) : VectSpace k where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.smul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_neg := R.add_neg
  add_comm := R.add_comm
  one_smul := R.one_smul
  mul_smul := R.mul_smul
  smul_add := R.smul_add
  add_smul := R.add_smul

/-- A group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one

/-- A small site: a category equipped with a collection of covering families. -/
structure Site where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  Cover : Obj → Type
  CoverIdx : ∀ {U}, Cover U → Type
  coverObj : ∀ {U} (c : Cover U), CoverIdx c → Obj
  coverMap : ∀ {U} (c : Cover U) (i : CoverIdx c), Hom (coverObj c i) U

/-- A sheaf of groups on a site `C`. -/
structure GroupSheaf (C : Site) where
  obj : C.Obj → Grp
  map : ∀ {U V}, C.Hom U V → (obj V).Carrier → (obj U).Carrier
  map_id : ∀ U x, map (C.id U) x = x
  map_comp : ∀ {U V W} (g : C.Hom V W) (f : C.Hom U V) x,
    map (C.comp g f) x = map f (map g x)
  map_one : ∀ {U V} (f : C.Hom U V), map f (obj V).one = (obj U).one
  map_mul : ∀ {U V} (f : C.Hom U V) x y,
    map f ((obj V).mul x y) = (obj U).mul (map f x) (map f y)
  sheaf : ∀ (U : C.Obj) (c : C.Cover U)
    (s : ∀ i : C.CoverIdx c, (obj (C.coverObj c i)).Carrier),
    (∀ (i j : C.CoverIdx c) (W : C.Obj)
      (g : C.Hom W (C.coverObj c i)) (h : C.Hom W (C.coverObj c j)),
      C.comp (C.coverMap c i) g = C.comp (C.coverMap c j) h →
      map g (s i) = map h (s j)) →
    ∃ x : (obj U).Carrier, (∀ i, map (C.coverMap c i) x = s i) ∧ ∀ y, (∀ i, map (C.coverMap c i) y = s i) → y = x

/-- The action-groupoid site `C ⋊ G` presenting the classifying stack `BG`. -/
def stackSite (C : Site) (G : GroupSheaf C) : Site where
  Obj := C.Obj
  Hom := fun U V => C.Hom U V × (G.obj U).Carrier
  id := fun U => (C.id U, (G.obj U).one)
  comp := fun {X _ _} p2 p1 =>
    (C.comp p2.1 p1.1, (G.obj X).mul (G.map p1.1 p2.2) p1.2)
  id_comp := by
    intro X Y p
    cases p with
    | mk f g =>
      change (C.comp (C.id Y) f, (G.obj X).mul (G.map f (G.obj Y).one) g) = (f, g)
      rw [C.id_comp, G.map_one, (G.obj X).one_mul]
  comp_id := by
    intro X Y p
    cases p with
    | mk f g =>
      change (C.comp f (C.id X), (G.obj X).mul (G.map (C.id X) g) (G.obj X).one) = (f, g)
      rw [C.comp_id, G.map_id, (G.obj X).mul_one]
  comp_assoc := by
    intro W X Y Z p3 p2 p1
    cases p3 with | mk h g3 =>
    cases p2 with | mk g g2 =>
    cases p1 with | mk f g1 =>
      change (C.comp (C.comp h g) f,
        (G.obj W).mul (G.map f ((G.obj X).mul (G.map g g3) g2)) g1) =
        (C.comp h (C.comp g f),
        (G.obj W).mul (G.map (C.comp g f) g3) ((G.obj W).mul (G.map f g2) g1))
      rw [C.comp_assoc, G.map_mul, G.map_comp, (G.obj W).mul_assoc]
  Cover := C.Cover
  CoverIdx := C.CoverIdx
  coverObj := C.coverObj
  coverMap := fun c i => (C.coverMap c i, (G.obj (C.coverObj c i)).one)

/-- A sheaf of `k`-vector spaces on a site `S`. -/
structure VectSheaf (k : KField) (S : Site) where
  obj : S.Obj → VectSpace k
  map : ∀ {U V}, S.Hom U V → (obj V).Carrier → (obj U).Carrier
  map_id : ∀ U x, map (S.id U) x = x
  map_comp : ∀ {U V W} (g : S.Hom V W) (f : S.Hom U V) x,
    map (S.comp g f) x = map f (map g x)
  map_add : ∀ {U V} (f : S.Hom U V) x y,
    map f ((obj V).add x y) = (obj U).add (map f x) (map f y)
  map_smul : ∀ {U V} (f : S.Hom U V) a x,
    map f ((obj V).smul a x) = (obj U).smul a (map f x)
  sheaf : ∀ (U : S.Obj) (c : S.Cover U)
    (s : ∀ i : S.CoverIdx c, (obj (S.coverObj c i)).Carrier),
    (∀ (i j : S.CoverIdx c) (W : S.Obj)
      (g : S.Hom W (S.coverObj c i)) (h : S.Hom W (S.coverObj c j)),
      S.comp (S.coverMap c i) g = S.comp (S.coverMap c j) h →
      map g (s i) = map h (s j)) →
    ∃ x : (obj U).Carrier, (∀ i, map (S.coverMap c i) x = s i) ∧ ∀ y, (∀ i, map (S.coverMap c i) y = s i) → y = x

/-- A morphism of sheaves of `k`-vector spaces on a site `S`. -/
structure VectSheafHom {k : KField} {S : Site} (F1 F2 : VectSheaf k S) where
  app : ∀ U : S.Obj, (F1.obj U).Carrier → (F2.obj U).Carrier
  app_add : ∀ U x y, app U ((F1.obj U).add x y) = (F2.obj U).add (app U x) (app U y)
  app_smul : ∀ U a x, app U ((F1.obj U).smul a x) = (F2.obj U).smul a (app U x)
  nat : ∀ {U V} (f : S.Hom U V) x, app U (F1.map f x) = F2.map f (app V x)

/-- Identity morphism of sheaves of `k`-vector spaces. -/
def vectSheafId {k : KField} {S : Site} (F : VectSheaf k S) : VectSheafHom F F where
  app := fun _ x => x
  app_add := fun _ _ _ => rfl
  app_smul := fun _ _ _ => rfl
  nat := fun _ _ => rfl

/-- Composition of morphisms of sheaves of `k`-vector spaces. -/
def vectSheafComp {k : KField} {S : Site} {F1 F2 F3 : VectSheaf k S}
    (ψ : VectSheafHom F2 F3) (φ : VectSheafHom F1 F2) : VectSheafHom F1 F3 where
  app := fun U x => ψ.app U (φ.app U x)
  app_add := fun U x y => by rw [φ.app_add, ψ.app_add]
  app_smul := fun U a x => by rw [φ.app_smul, ψ.app_smul]
  nat := fun f x => by rw [φ.nat, ψ.nat]

/-- A `G`-equivariant sheaf of `k`-vector spaces on `C`. -/
structure EquivSheaf (k : KField) (C : Site) (G : GroupSheaf C) where
  base : VectSheaf k C
  act : ∀ U : C.Obj, (G.obj U).Carrier → (base.obj U).Carrier → (base.obj U).Carrier
  act_one : ∀ U x, act U (G.obj U).one x = x
  act_mul : ∀ U g h x, act U ((G.obj U).mul g h) x = act U g (act U h x)
  act_add : ∀ U g x y, act U g ((base.obj U).add x y) = (base.obj U).add (act U g x) (act U g y)
  act_smul : ∀ U g a x, act U g ((base.obj U).smul a x) = (base.obj U).smul a (act U g x)
  act_nat : ∀ {U V} (f : C.Hom U V) g x,
    base.map f (act V g x) = act U (G.map f g) (base.map f x)

/-- A morphism of `G`-equivariant sheaves of `k`-vector spaces on `C`. -/
structure EquivSheafHom {k : KField} {C : Site} {G : GroupSheaf C}
    (E1 E2 : EquivSheaf k C G) where
  toBase : VectSheafHom E1.base E2.base
  equiv : ∀ U g x, toBase.app U (E1.act U g x) = E2.act U g (toBase.app U x)

/-- Identity morphism of `G`-equivariant sheaves. -/
def equivSheafId {k : KField} {C : Site} {G : GroupSheaf C}
    (E : EquivSheaf k C G) : EquivSheafHom E E where
  toBase := vectSheafId E.base
  equiv := fun _ _ _ => rfl

/-- Composition of morphisms of `G`-equivariant sheaves. -/
def equivSheafComp {k : KField} {C : Site} {G : GroupSheaf C}
    {E1 E2 E3 : EquivSheaf k C G}
    (ψ : EquivSheafHom E2 E3) (φ : EquivSheafHom E1 E2) : EquivSheafHom E1 E3 where
  toBase := vectSheafComp ψ.toBase φ.toBase
  equiv := fun U g x => by
    change ψ.toBase.app U (φ.toBase.app U (E1.act U g x)) = _
    rw [φ.equiv, ψ.equiv]; rfl

/-- An isomorphism in the category of `G`-equivariant sheaves of `k`-vector spaces. -/
structure EquivSheafIso {k : KField} {C : Site} {G : GroupSheaf C}
    (E1 E2 : EquivSheaf k C G) where
  toHom : EquivSheafHom E1 E2
  invHom : EquivSheafHom E2 E1
  left_inv : ∀ U x, invHom.toBase.app U (toHom.toBase.app U x) = x
  right_inv : ∀ U y, toHom.toBase.app U (invHom.toBase.app U y) = y

/-- A sheaf of commutative `k`-algebras on a site `C`. -/
structure AlgSheaf (k : KField) (C : Site) where
  obj : C.Obj → KAlg k
  map : ∀ {U V}, C.Hom U V → (obj V).Carrier → (obj U).Carrier
  map_id : ∀ U x, map (C.id U) x = x
  map_comp : ∀ {U V W} (g : C.Hom V W) (f : C.Hom U V) x,
    map (C.comp g f) x = map f (map g x)
  map_one : ∀ {U V} (f : C.Hom U V), map f (obj V).one = (obj U).one
  map_add : ∀ {U V} (f : C.Hom U V) x y,
    map f ((obj V).add x y) = (obj U).add (map f x) (map f y)
  map_mul : ∀ {U V} (f : C.Hom U V) x y,
    map f ((obj V).mul x y) = (obj U).mul (map f x) (map f y)
  map_smul : ∀ {U V} (f : C.Hom U V) a x,
    map f ((obj V).smul a x) = (obj U).smul a (map f x)
  sheaf : ∀ (U : C.Obj) (c : C.Cover U)
    (s : ∀ i : C.CoverIdx c, (obj (C.coverObj c i)).Carrier),
    (∀ (i j : C.CoverIdx c) (W : C.Obj)
      (g : C.Hom W (C.coverObj c i)) (h : C.Hom W (C.coverObj c j)),
      C.comp (C.coverMap c i) g = C.comp (C.coverMap c j) h →
      map g (s i) = map h (s j)) →
    ∃ x : (obj U).Carrier, (∀ i, map (C.coverMap c i) x = s i) ∧ ∀ y, (∀ i, map (C.coverMap c i) y = s i) → y = x

/-- Finite sum in a commutative `k`-algebra over `Fin n`. -/
def finSum {k : KField} (R : KAlg k) : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (finSum R (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- Kronecker delta matrix entry in `R`. -/
def kron {k : KField} (R : KAlg k) {n : Nat} (i j : Fin n) : R.Carrier :=
  if i = j then R.one else R.zero

/-- Matrix multiplication over a `k`-algebra `R`. -/
def matMul {k : KField} (R : KAlg k) {n : Nat}
    (A B : Fin n → Fin n → R.Carrier) (i j : Fin n) : R.Carrier :=
  finSum R (fun r => R.mul (A i r) (B r j))

/-- Matrix-vector product over a `k`-algebra `R`. -/
def matVec {k : KField} (R : KAlg k) {n : Nat}
    (A : Fin n → Fin n → R.Carrier) (v : Fin n → R.Carrier) (i : Fin n) : R.Carrier :=
  finSum R (fun r => R.mul (A i r) (v r))

/-- A rank-`n` algebraic representation `ρ : G → GL_n(O)` over a ringed site `(C, O)`. -/
structure AlgRep (k : KField) (C : Site) (O : AlgSheaf k C) (G : GroupSheaf C) (n : Nat) where
  mat : ∀ U : C.Obj, (G.obj U).Carrier → Fin n → Fin n → (O.obj U).Carrier
  mat_one : ∀ U i j, mat U (G.obj U).one i j = kron (O.obj U) i j
  mat_mul : ∀ U g h i j,
    mat U ((G.obj U).mul g h) i j = matMul (O.obj U) (mat U g) (mat U h) i j
  mat_nat : ∀ {U V} (f : C.Hom U V) g i j,
    O.map f (mat V g i j) = mat U (G.map f g) i j

/-- Morphism of algebraic representations `ρ₁ → ρ₂` (intertwining matrix over `O`). -/
structure AlgRepHom {k : KField} {C : Site} {O : AlgSheaf k C} {G : GroupSheaf C}
    {m n : Nat} (ρ1 : AlgRep k C O G m) (ρ2 : AlgRep k C O G n) where
  mat : ∀ U : C.Obj, Fin n → Fin m → (O.obj U).Carrier
  mat_nat : ∀ {U V} (f : C.Hom U V) i j, O.map f (mat V i j) = mat U i j
  intertwine : ∀ U g i j,
    finSum (O.obj U) (fun r => (O.obj U).mul (mat U i r) (ρ1.mat U g r j)) =
    finSum (O.obj U) (fun r => (O.obj U).mul (ρ2.mat U g i r) (mat U r j))

/-- Underlying `k`-vector space of `O(U)^n`. -/
def freeVect (k : KField) (R : KAlg k) (n : Nat) : VectSpace k where
  Carrier := Fin n → R.Carrier
  zero := fun _ => R.zero
  add := fun v w i => R.add (v i) (w i)
  neg := fun v i => R.neg (v i)
  smul := fun a v i => R.smul a (v i)
  add_assoc := fun x y z => funext fun i => R.add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => R.zero_add (x i)
  add_neg := fun x => funext fun i => R.add_neg (x i)
  add_comm := fun x y => funext fun i => R.add_comm (x i) (y i)
  one_smul := fun x => funext fun i => R.one_smul (x i)
  mul_smul := fun a b x => funext fun i => R.mul_smul a b (x i)
  smul_add := fun a x y => funext fun i => R.smul_add a (x i) (y i)
  add_smul := fun a b x => funext fun i => R.add_smul a b (x i)

/-- The free rank-`n` sheaf of `k`-vector spaces `O^n` on `(C, O)`. -/
def freeVectSheaf (k : KField) (C : Site) (O : AlgSheaf k C) (n : Nat) : VectSheaf k C where
  obj := fun U => freeVect k (O.obj U) n
  map := fun f v i => O.map f (v i)
  map_id := fun U v => funext fun i => O.map_id U (v i)
  map_comp := fun g f v => funext fun i => O.map_comp g f (v i)
  map_add := fun f v w => funext fun i => O.map_add f (v i) (w i)
  map_smul := fun f a v => funext fun i => O.map_smul f a (v i)
  sheaf := by
    intro U c s hmatch
    have hcomp : ∀ r : Fin n, ∃ x : (O.obj U).Carrier, (∀ i, O.map (C.coverMap c i) x = s i r) ∧ ∀ y, (∀ i, O.map (C.coverMap c i) y = s i r) → y = x := by
      intro r
      apply O.sheaf U c (fun i => s i r)
      intro i j W g h hcomm
      exact congrFun (hmatch i j W g h hcomm) r
    have hexFin :
        ∀ (m : Nat) (P : Fin m → (O.obj U).Carrier → Prop),
          (∀ r : Fin m, ∃ x : (O.obj U).Carrier, P r x ∧ ∀ y, P r y → y = x) →
          ∃ f : Fin m → (O.obj U).Carrier, (∀ r : Fin m, P r (f r)) ∧ ∀ g, (∀ r : Fin m, P r (g r)) → g = f := by
      intro m
      induction m with
      | zero =>
        intro _ _
        exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun _ _ => funext fun r => Fin.elim0 r⟩
      | succ m ih =>
        intro P h
        rcases ih (fun r x => P r.castSucc x) (fun r => h r.castSucc) with ⟨f0, hf0, huniq0⟩
        rcases h ⟨m, Nat.lt_succ_self m⟩ with ⟨xm, hxm, huniqm⟩
        refine ⟨fun r => if hr : r.val < m then f0 ⟨r.val, hr⟩ else xm, ?_, ?_⟩
        · intro r
          dsimp only
          by_cases hr : r.val < m
          · rw [dif_pos hr]; exact hf0 ⟨r.val, hr⟩
          · rw [dif_neg hr]
            have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by show r.val = m; have := r.isLt; omega)
            rw [heq]; exact hxm
        · intro g hg
          funext r
          by_cases hr : r.val < m
          · rw [dif_pos hr]
            exact congrFun (huniq0 (fun j => g j.castSucc) (fun j => hg j.castSucc)) ⟨r.val, hr⟩
          · rw [dif_neg hr]
            have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by show r.val = m; have := r.isLt; omega)
            rw [heq]; exact huniqm (g ⟨m, Nat.lt_succ_self m⟩) (hg ⟨m, Nat.lt_succ_self m⟩)
    rcases hexFin n _ hcomp with ⟨v, hv, huniq⟩
    refine ⟨v, fun i => funext fun r => hv r i, fun w hw => ?_⟩
    exact huniq w (fun r i => congrFun (hw i) r)

/-- Predicate stating that `E` is the quasi-coherent `G`-equivariant sheaf `Q(ρ)`. -/
def IsQCohSheaf (k : KField) (C : Site) (O : AlgSheaf k C) (G : GroupSheaf C)
    (n : Nat) (ρ : AlgRep k C O G n) (E : EquivSheaf k C G) : Prop :=
  ∃ h : E.base = freeVectSheaf k C O n,
    (Eq.rec (motive := fun b _ => ∀ U, (G.obj U).Carrier → (b.obj U).Carrier → (b.obj U).Carrier)
      E.act h) = fun U g v => matVec (O.obj U) (ρ.mat U g) v

/--
Main theorem (`mo-471083`):
1. **Characterization of `Sh_Vect(BG)`**: For every field `k`, site `C`, and group sheaf
   `G` on `C`, the category `VectSheaf k (stackSite C G)` is isomorphic to
   `EquivSheaf k C G` via mutually inverse functors preserving identities, composition,
   and hom-sets (full and faithful).
2. **Quasi-coherent embedding**: Over any ringed site `(C, O)` of `k`-algebras, every
   rank-`n` algebraic representation `ρ : G → GL_n(O)` induces a `G`-equivariant sheaf
   `Q(ρ)` satisfying `IsQCohSheaf`, with `O`-linear `G`-action, functorially in
   representation morphisms `AlgRepHom`.
3. **Strict separation `QCoh(BG) ⊊ Sh_Vect(BG)`**: For every field `k` with `1 + 1 ≠ 0`,
   there exist a ringed site `(C, O)` with terminal object `pt` (`O.obj pt = selfKAlg k`),
   a group sheaf `G` on `C`, and two `G`-equivariant sheaves `E₀, E_τ : EquivSheaf k C G`
   such that:
   - `E₀` is non-zero yet has vanishing global sections `E₀(pt) = 0`, and is not
     isomorphic in `EquivSheaf k C G` to any quasi-coherent sheaf `Q(ρ)`;
   - `E_τ` has underlying vector-space sheaf `O` (`∀ U, E_τ.base.obj U = algVect k (O.obj U)`)
     with trivial `G(pt)`-action, yet its `G`-action is non-`O`-linear and `E_τ` is not
     isomorphic in `EquivSheaf k C G` to any quasi-coherent sheaf `Q(ρ)`.
-/
theorem main :
    (∀ (k : KField) (C : Site) (G : GroupSheaf C),
      ∃ (toEquivObj : VectSheaf k (stackSite C G) → EquivSheaf k C G)
        (toStackObj : EquivSheaf k C G → VectSheaf k (stackSite C G))
        (toEquivHom : ∀ {F1 F2 : VectSheaf k (stackSite C G)},
          VectSheafHom F1 F2 → EquivSheafHom (toEquivObj F1) (toEquivObj F2))
        (toStackHom : ∀ {E1 E2 : EquivSheaf k C G},
          EquivSheafHom E1 E2 → VectSheafHom (toStackObj E1) (toStackObj E2)),
        (∀ F, toStackObj (toEquivObj F) = F) ∧
        (∀ E, toEquivObj (toStackObj E) = E) ∧
        (∀ F, toEquivHom (vectSheafId F) = equivSheafId (toEquivObj F)) ∧
        (∀ E, toStackHom (equivSheafId E) = vectSheafId (toStackObj E)) ∧
        (∀ {F1 F2 F3} (ψ : VectSheafHom F2 F3) (φ : VectSheafHom F1 F2),
          toEquivHom (vectSheafComp ψ φ) = equivSheafComp (toEquivHom ψ) (toEquivHom φ)) ∧
        (∀ {E1 E2 E3} (ψ : EquivSheafHom E2 E3) (φ : EquivSheafHom E1 E2),
          toStackHom (equivSheafComp ψ φ) = vectSheafComp (toStackHom ψ) (toStackHom φ)) ∧
        (∀ {F1 F2} (φ1 φ2 : VectSheafHom F1 F2), toEquivHom φ1 = toEquivHom φ2 → φ1 = φ2) ∧
        (∀ {F1 F2} (ψ : EquivSheafHom (toEquivObj F1) (toEquivObj F2)),
          ∃ φ : VectSheafHom F1 F2, toEquivHom φ = ψ)) ∧
    (∀ (k : KField) (C : Site) (O : AlgSheaf k C) (G : GroupSheaf C),
      (∀ (n : Nat) (ρ : AlgRep k C O G n),
        ∃ E : EquivSheaf k C G,
          IsQCohSheaf k C O G n ρ E ∧
          ∀ (U : C.Obj) (g : (G.obj U).Carrier) (r : (O.obj U).Carrier)
            (v : Fin n → (O.obj U).Carrier) (i : Fin n),
            matVec (O.obj U) (ρ.mat U g) (fun j => (O.obj U).mul r (v j)) i =
            (O.obj U).mul r (matVec (O.obj U) (ρ.mat U g) v i)) ∧
      (∀ {m n : Nat} (ρ1 : AlgRep k C O G m) (ρ2 : AlgRep k C O G n)
         (E1 E2 : EquivSheaf k C G),
         IsQCohSheaf k C O G m ρ1 E1 →
         IsQCohSheaf k C O G n ρ2 E2 →
         AlgRepHom ρ1 ρ2 →
         Nonempty (EquivSheafHom E1 E2))) ∧
    (∀ (k : KField), k.add k.one k.one ≠ k.zero →
      ∃ (C : Site) (pt : C.Obj) (O : AlgSheaf k C) (G : GroupSheaf C)
        (E0 Eτ : EquivSheaf k C G),
        (∀ U : C.Obj, ∃ f : C.Hom U pt, ∀ g : C.Hom U pt, g = f) ∧
        O.obj pt = selfKAlg k ∧
        (∀ x : (E0.base.obj pt).Carrier, x = (E0.base.obj pt).zero) ∧
        (∃ (U : C.Obj) (x : (E0.base.obj U).Carrier), x ≠ (E0.base.obj U).zero) ∧
        (∀ (n : Nat) (ρ : AlgRep k C O G n) (E : EquivSheaf k C G),
          IsQCohSheaf k C O G n ρ E → ¬ Nonempty (EquivSheafIso E E0)) ∧
        (∀ U : C.Obj, Eτ.base.obj U = algVect k (O.obj U)) ∧
        (∀ (g : (G.obj pt).Carrier) (x : (Eτ.base.obj pt).Carrier), Eτ.act pt g x = x) ∧
        (∃ (U : C.Obj) (hU : Eτ.base.obj U = algVect k (O.obj U))
           (g : (G.obj U).Carrier) (r x : (O.obj U).Carrier),
           Eq.rec (motive := fun V _ => V.Carrier → V.Carrier) (Eτ.act U g) hU ((O.obj U).mul r x) ≠
           (O.obj U).mul r (Eq.rec (motive := fun V _ => V.Carrier → V.Carrier) (Eτ.act U g) hU x)) ∧
        (∀ (n : Nat) (ρ : AlgRep k C O G n) (E : EquivSheaf k C G),
          IsQCohSheaf k C O G n ρ E → ¬ Nonempty (EquivSheafIso E Eτ))) := by
  sorry

end OMA.S_mo_471083
