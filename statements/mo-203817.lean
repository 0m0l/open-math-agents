import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_203817

/-!
# Formalization of MathOverflow 203817: Comparing right and left quasi-representable bimodules

Given a V-bimodule T : D^op x C -> V that is left quasi-representable, we formalize:
1. The classical V = Set profunctor case: the canonical dual profunctor
   T^vee(C, D) = Nat_C(T(D, -), C(C, -)) is right representable via the explicit
   Yoneda evaluation two-sided inverse isomorphism, and G extends to a functor D -> C.
2. The enriched V = Ch(Z) case (Z-linear categories and chain-complex bimodules):
   the canonical dual bimodule T^vee(C, D)^k = Nat_{C-lin}(T(D, -)^{-k}, C(C, -))
   sends any homotopy left quasi-representable bimodule T to a homotopy right
   quasi-representable bimodule T^vee : C^op x D -> Ch(Z) represented by the same G(D).
3. Non-degenerate positive and negative witnesses:
   (a) a non-strictly-representable, homotopy left quasi-representable bimodule
       whose dual is homotopy right quasi-representable;
   (b) a quasi-isomorphic (non-cofibrant) left quasi-representable bimodule
       T = Z[0] + (Z --*2--> Z --q--> Z/2Z) whose naive underived dual T^vee
       has non-zero 2-torsion in H^0 and therefore cannot be isomorphic to Z[0]
       in Ho(Ch(Z)), proving why derived RHom / cofibrant replacement is required.
-/

/-! ### Part A: Classical Set-Profunctors -/

/-- Small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Covariant functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A Set-profunctor T : D^op x C -> Set (a bimodule C ~~> D). -/
structure Profunctor (C D : SmallCat) where
  val : D.Obj → C.Obj → Type
  lmap : ∀ {D1 D2 : D.Obj} {C1 : C.Obj}, D.Hom D1 D2 → val D2 C1 → val D1 C1
  rmap : ∀ {D1 : D.Obj} {C1 C2 : C.Obj}, C.Hom C1 C2 → val D1 C1 → val D1 C2
  lmap_id : ∀ {D1 : D.Obj} {C1 : C.Obj} (x : val D1 C1), lmap (D.id D1) x = x
  lmap_comp : ∀ {D1 D2 D3 : D.Obj} {C1 : C.Obj} (g : D.Hom D2 D3) (f : D.Hom D1 D2) (x : val D3 C1),
    lmap (D.comp g f) x = lmap f (lmap g x)
  rmap_id : ∀ {D1 : D.Obj} {C1 : C.Obj} (x : val D1 C1), rmap (C.id C1) x = x
  rmap_comp : ∀ {D1 : D.Obj} {C1 C2 C3 : C.Obj} (g : C.Hom C2 C3) (f : C.Hom C1 C2) (x : val D1 C1),
    rmap (C.comp g f) x = rmap g (rmap f x)
  comm : ∀ {D1 D2 : D.Obj} {C1 C2 : C.Obj} (u : D.Hom D1 D2) (v : C.Hom C1 C2) (x : val D2 C1),
    lmap u (rmap v x) = rmap v (lmap u x)

/-- Natural transformation from T(D, -) to C(C0, -) as left C-modules. -/
structure LeftProfNat {C D : SmallCat} (T : Profunctor C D) (d : D.Obj) (c0 : C.Obj) where
  app : ∀ c : C.Obj, T.val d c → C.Hom c0 c
  nat : ∀ {c1 c2 : C.Obj} (v : C.Hom c1 c2) (x : T.val d c1),
    app c2 (T.rmap v x) = C.comp v (app c1 x)

/-- Canonical dual profunctor T^vee : C^op x D -> Set defined by
    T^vee(c, d) = Nat_C(T(d, -), C(c, -)). -/
def dualProfunctor {C D : SmallCat} (T : Profunctor C D) : Profunctor D C where
  val := fun c d => LeftProfNat T d c
  lmap := fun {c1 c2 d} v eta => {
    app := fun x m => C.comp (eta.app x m) v
    nat := fun u m => by rw [eta.nat u m, C.comp_assoc]
  }
  rmap := fun {c d1 d2} u eta => {
    app := fun x m => eta.app x (T.lmap u m)
    nat := fun v m => by rw [T.comm u v m, eta.nat v (T.lmap u m)]
  }
  lmap_id := fun eta => by
    cases eta; congr 1; funext x m; exact C.comp_id _
  lmap_comp := fun g f eta => by
    cases eta; congr 1; funext x m; exact (C.comp_assoc _ _ _).symm
  rmap_id := fun eta => by
    cases eta; congr 1; funext x m; rw [T.lmap_id]
  rmap_comp := fun g f eta => by
    cases eta; congr 1; funext x m; rw [T.lmap_comp]
  comm := fun u v eta => by
    cases eta; rfl

/-- Left representability data for a Set-profunctor T : D^op x C -> Set:
    for each d : D, an object G(d) : C and a natural isomorphism T(d, -) ~= C(G(d), -). -/
structure LeftRepData {C D : SmallCat} (T : Profunctor C D) where
  repObj : D.Obj → C.Obj
  toHom : ∀ (d : D.Obj) (c : C.Obj), T.val d c → C.Hom (repObj d) c
  fromHom : ∀ (d : D.Obj) (c : C.Obj), C.Hom (repObj d) c → T.val d c
  to_from : ∀ (d : D.Obj) (c : C.Obj) (f : C.Hom (repObj d) c), toHom d c (fromHom d c f) = f
  from_to : ∀ (d : D.Obj) (c : C.Obj) (x : T.val d c), fromHom d c (toHom d c x) = x
  nat_to : ∀ (d : D.Obj) {c1 c2 : C.Obj} (v : C.Hom c1 c2) (x : T.val d c1),
    toHom d c2 (T.rmap v x) = C.comp v (toHom d c1 x)

/-- Canonical Yoneda evaluation map T^vee(c, d) -> C(c, G(d)). -/
def dualProfEval {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    (c : C.Obj) (d : D.Obj) (eta : (dualProfunctor T).val c d) : C.Hom c (R.repObj d) :=
  eta.app (R.repObj d) (R.fromHom d (R.repObj d) (C.id (R.repObj d)))

/-! ### Part B: Enriched V = Ch(Z) Framework -/

/-- Abelian group (self-contained, constructive). -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_zero : ∀ x : Carrier, add x zero = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  add_comm : ∀ x y : Carrier, add x y = add y x

/-- Additive group homomorphism. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ x y : G.Carrier, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Cochain complex of abelian groups (cohomological grading: d^n : deg n -> deg (n + 1)). -/
structure ChainCplx where
  deg : Int → AbGroup
  d : ∀ n : Int, AbHom (deg n) (deg (n + 1))
  d_sq : ∀ (n : Int) (x : (deg n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (deg ((n + 1) + 1)).zero

/-- Degree-0 chain map between cochain complexes. -/
structure ChainMap (A B : ChainCplx) where
  f : ∀ n : Int, AbHom (A.deg n) (B.deg n)
  comm : ∀ (n : Int) (x : (A.deg n).Carrier),
    (B.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((A.d n).toFun x)

/-- Cohomology quotient H^n(A) = ker(d^n) / im(d^{n-1}) represented via cycles and boundaries. -/
def IsCocycle (A : ChainCplx) (n : Int) (x : (A.deg n).Carrier) : Prop :=
  (A.d n).toFun x = (A.deg (n + 1)).zero

def IsCoboundary (A : ChainCplx) (n : Int) (x : (A.deg n).Carrier) : Prop :=
  ∃ y : (A.deg (n - 1)).Carrier,
    (by omega : (n - 1) + 1 = n) ▸ ((A.d (n - 1)).toFun y) = x

/-- A chain map is a quasi-isomorphism if it induces a bijection on H^n for all n : Int. -/
def IsQuasiIso {A B : ChainCplx} (phi : ChainMap A B) : Prop :=
  (∀ (n : Int) (x : (A.deg n).Carrier),
    IsCocycle A n x → IsCoboundary B n ((phi.f n).toFun x) → IsCoboundary A n x) ∧
  (∀ (n : Int) (y : (B.deg n).Carrier),
    IsCocycle B n y →
    ∃ (x : (A.deg n).Carrier), IsCocycle A n x ∧
      IsCoboundary B n ((B.deg n).add ((phi.f n).toFun x) ((B.deg n).neg y)))

/-- Small Z-linear category (Ab-enriched category). -/
structure LinearCat where
  Obj : Type
  Hom : Obj → Obj → AbGroup
  id : ∀ X : Obj, (Hom X X).Carrier
  comp : ∀ {X Y Z : Obj}, (Hom Y Z).Carrier → (Hom X Y).Carrier → (Hom X Z).Carrier
  id_comp : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : (Hom Y Z).Carrier) (g : (Hom X Y).Carrier) (f : (Hom W X).Carrier),
    comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z : Obj} (g1 g2 : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).add g1 g2) f = (Hom X Z).add (comp g1 f) (comp g2 f)
  comp_add_right : ∀ {X Y Z : Obj} (g : (Hom Y Z).Carrier) (f1 f2 : (Hom X Y).Carrier),
    comp g ((Hom X Y).add f1 f2) = (Hom X Z).add (comp g f1) (comp g f2)

/-- Left C-module valued in Ch(Z). -/
structure LeftChMod (C : LinearCat) where
  obj : C.Obj → ChainCplx
  act : ∀ {X Y : C.Obj}, (C.Hom X Y).Carrier → ∀ (n : Int),
    AbHom ((obj X).deg n) ((obj Y).deg n)
  act_d : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((obj X).deg n).Carrier),
    ((obj Y).d n).toFun ((act f n).toFun m) = (act f (n + 1)).toFun (((obj X).d n).toFun m)
  act_id : ∀ (X : C.Obj) (n : Int) (m : ((obj X).deg n).Carrier),
    (act (C.id X) n).toFun m = m
  act_comp : ∀ {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier)
    (n : Int) (m : ((obj X).deg n).Carrier),
    (act (C.comp g f) n).toFun m = (act g n).toFun ((act f n).toFun m)
  act_add : ∀ {X Y : C.Obj} (f1 f2 : (C.Hom X Y).Carrier) (n : Int) (m : ((obj X).deg n).Carrier),
    (act ((C.Hom X Y).add f1 f2) n).toFun m =
    ((obj Y).deg n).add ((act f1 n).toFun m) ((act f2 n).toFun m)

/-- Right C-module valued in Ch(Z). -/
structure RightChMod (C : LinearCat) where
  obj : C.Obj → ChainCplx
  act : ∀ {X Y : C.Obj}, (C.Hom X Y).Carrier → ∀ (n : Int),
    AbHom ((obj Y).deg n) ((obj X).deg n)
  act_d : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((obj Y).deg n).Carrier),
    ((obj X).d n).toFun ((act f n).toFun m) = (act f (n + 1)).toFun (((obj Y).d n).toFun m)
  act_id : ∀ (X : C.Obj) (n : Int) (m : ((obj X).deg n).Carrier),
    (act (C.id X) n).toFun m = m
  act_comp : ∀ {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier)
    (n : Int) (m : ((obj Z).deg n).Carrier),
    (act (C.comp g f) n).toFun m = (act f n).toFun ((act g n).toFun m)
  act_add : ∀ {X Y : C.Obj} (f1 f2 : (C.Hom X Y).Carrier) (n : Int) (m : ((obj Y).deg n).Carrier),
    (act ((C.Hom X Y).add f1 f2) n).toFun m =
    ((obj X).deg n).add ((act f1 n).toFun m) ((act f2 n).toFun m)

/-- Morphism of left C-modules in Ch(Z). -/
structure LeftChModHom {C : LinearCat} (M N : LeftChMod C) where
  app : ∀ X : C.Obj, ChainMap (M.obj X) (N.obj X)
  nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((M.obj X).deg n).Carrier),
    ((app Y).f n).toFun ((M.act f n).toFun m) = (N.act f n).toFun (((app X).f n).toFun m)

/-- Chain homotopy equivalence of left C-modules in Ch(Z). -/
structure LeftChModHtpyEquiv {C : LinearCat} (M N : LeftChMod C) where
  toN : LeftChModHom M N
  toM : LeftChModHom N M
  hM : ∀ (X : C.Obj) (n : Int), AbHom ((M.obj X).deg (n + 1)) ((M.obj X).deg n)
  hM_nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((M.obj X).deg (n + 1)).Carrier),
    (hM Y n).toFun ((M.act f (n + 1)).toFun m) = (M.act f n).toFun ((hM X n).toFun m)
  htpyM : ∀ (X : C.Obj) (n : Int) (m : ((M.obj X).deg (n + 1)).Carrier),
    ((M.obj X).deg (n + 1)).add
      (((toM.app X).f (n + 1)).toFun (((toN.app X).f (n + 1)).toFun m))
      (((M.obj X).deg (n + 1)).neg m) =
    ((M.obj X).deg (n + 1)).add
      (((M.obj X).d n).toFun ((hM X n).toFun m))
      ((hM X (n + 1)).toFun (((M.obj X).d (n + 1)).toFun m))
  hN : ∀ (X : C.Obj) (n : Int), AbHom ((N.obj X).deg (n + 1)) ((N.obj X).deg n)
  hN_nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((N.obj X).deg (n + 1)).Carrier),
    (hN Y n).toFun ((N.act f (n + 1)).toFun m) = (N.act f n).toFun ((hN X n).toFun m)
  htpyN : ∀ (X : C.Obj) (n : Int) (m : ((N.obj X).deg (n + 1)).Carrier),
    ((N.obj X).deg (n + 1)).add
      (((toN.app X).f (n + 1)).toFun (((toM.app X).f (n + 1)).toFun m))
      (((N.obj X).deg (n + 1)).neg m) =
    ((N.obj X).deg (n + 1)).add
      (((N.obj X).d n).toFun ((hN X n).toFun m))
      ((hN X (n + 1)).toFun (((N.obj X).d (n + 1)).toFun m))

/-- Morphism of right C-modules in Ch(Z). -/
structure RightChModHom {C : LinearCat} (M N : RightChMod C) where
  app : ∀ X : C.Obj, ChainMap (M.obj X) (N.obj X)
  nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((M.obj Y).deg n).Carrier),
    ((app X).f n).toFun ((M.act f n).toFun m) = (N.act f n).toFun (((app Y).f n).toFun m)

/-- Chain homotopy equivalence of right C-modules in Ch(Z). -/
structure RightChModHtpyEquiv {C : LinearCat} (M N : RightChMod C) where
  toN : RightChModHom M N
  toM : RightChModHom N M
  hM : ∀ (X : C.Obj) (n : Int), AbHom ((M.obj X).deg (n + 1)) ((M.obj X).deg n)
  hM_nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((M.obj Y).deg (n + 1)).Carrier),
    (hM X n).toFun ((M.act f (n + 1)).toFun m) = (M.act f n).toFun ((hM Y n).toFun m)
  htpyM : ∀ (X : C.Obj) (n : Int) (m : ((M.obj X).deg (n + 1)).Carrier),
    ((M.obj X).deg (n + 1)).add
      (((toM.app X).f (n + 1)).toFun (((toN.app X).f (n + 1)).toFun m))
      (((M.obj X).deg (n + 1)).neg m) =
    ((M.obj X).deg (n + 1)).add
      (((M.obj X).d n).toFun ((hM X n).toFun m))
      ((hM X (n + 1)).toFun (((M.obj X).d (n + 1)).toFun m))
  hN : ∀ (X : C.Obj) (n : Int), AbHom ((N.obj X).deg (n + 1)) ((N.obj X).deg n)
  hN_nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (n : Int) (m : ((N.obj Y).deg (n + 1)).Carrier),
    (hN X n).toFun ((N.act f (n + 1)).toFun m) = (N.act f n).toFun ((hN Y n).toFun m)
  htpyN : ∀ (X : C.Obj) (n : Int) (m : ((N.obj X).deg (n + 1)).Carrier),
    ((N.obj X).deg (n + 1)).add
      (((toN.app X).f (n + 1)).toFun (((toM.app X).f (n + 1)).toFun m))
      (((N.obj X).deg (n + 1)).neg m) =
    ((N.obj X).deg (n + 1)).add
      (((N.obj X).d n).toFun ((hN X n).toFun m))
      ((hN X (n + 1)).toFun (((N.obj X).d (n + 1)).toFun m))

/-- Zero abelian group. -/
def zeroAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Cochain complex concentrated in degree 0 with fiber G. -/
def deg0Cplx (G : AbGroup) : ChainCplx where
  deg := fun n => match n with
    | Int.ofNat 0 => G
    | Int.ofNat (_ + 1) => zeroAb
    | Int.negSucc _ => zeroAb
  d := fun n => {
    toFun := fun _ => match n + 1 with
      | Int.ofNat 0 => G.zero
      | Int.ofNat (_ + 1) => ()
      | Int.negSucc _ => ()
    map_add := fun _ _ => by
      cases h : n + 1 with
      | ofNat k =>
        cases k with
        | zero => exact (G.zero_add G.zero).symm
        | succ _ => rfl
      | negSucc _ => rfl
  }
  d_sq := fun n _ => by
    cases h : (n + 1) + 1 with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ _ => rfl
    | negSucc _ => rfl

/-- Representable left C-module C(X0, -)[0] concentrated in degree 0. -/
def repLeftChMod (C : LinearCat) (X0 : C.Obj) : LeftChMod C where
  obj := fun X => deg0Cplx (C.Hom X0 X)
  act := fun {X Y} f n => {
    toFun := match n with
      | Int.ofNat 0 => fun m => C.comp f m
      | Int.ofNat (_ + 1) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun m1 m2 => C.comp_add_right f m1 m2
      | Int.ofNat (_ + 1) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  act_d := fun {X Y} f n _ => by
    dsimp only [deg0Cplx]
    generalize n + 1 = k
    cases k with
    | ofNat j =>
      cases j with
      | zero =>
        change (C.Hom X0 Y).zero = C.comp f (C.Hom X0 X).zero
        have h1 := C.comp_add_right f (C.Hom X0 X).zero (C.Hom X0 X).zero
        rw [(C.Hom X0 X).zero_add] at h1
        have h2 := congrArg ((C.Hom X0 Y).add ((C.Hom X0 Y).neg (C.comp f (C.Hom X0 X).zero))) h1
        rw [(C.Hom X0 Y).add_left_neg, ← (C.Hom X0 Y).add_assoc, (C.Hom X0 Y).add_left_neg,
            (C.Hom X0 Y).zero_add] at h2
        exact h2
      | succ _ => rfl
    | negSucc _ => rfl
  act_id := fun X n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact C.id_comp m
      | succ _ => rfl
    | negSucc _ => rfl
  act_comp := fun g f n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact C.comp_assoc g f m
      | succ _ => rfl
    | negSucc _ => rfl
  act_add := fun f1 f2 n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact C.comp_add_left f1 f2 m
      | succ _ => rfl
    | negSucc _ => rfl

/-- Representable right C-module C(-, Y0)[0] concentrated in degree 0. -/
def repRightChMod (C : LinearCat) (Y0 : C.Obj) : RightChMod C where
  obj := fun X => deg0Cplx (C.Hom X Y0)
  act := fun {X Y} f n => {
    toFun := match n with
      | Int.ofNat 0 => fun m => C.comp m f
      | Int.ofNat (_ + 1) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun m1 m2 => C.comp_add_left m1 m2 f
      | Int.ofNat (_ + 1) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  act_d := fun {X Y} f n _ => by
    dsimp only [deg0Cplx]
    generalize n + 1 = k
    cases k with
    | ofNat j =>
      cases j with
      | zero =>
        change (C.Hom X Y0).zero = C.comp (C.Hom Y Y0).zero f
        have h1 := C.comp_add_left (C.Hom Y Y0).zero (C.Hom Y Y0).zero f
        rw [(C.Hom Y Y0).zero_add] at h1
        have h2 := congrArg ((C.Hom X Y0).add ((C.Hom X Y0).neg (C.comp (C.Hom Y Y0).zero f))) h1
        rw [(C.Hom X Y0).add_left_neg, ← (C.Hom X Y0).add_assoc, (C.Hom X Y0).add_left_neg,
            (C.Hom X Y0).zero_add] at h2
        exact h2
      | succ _ => rfl
    | negSucc _ => rfl
  act_id := fun X n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact C.comp_id m
      | succ _ => rfl
    | negSucc _ => rfl
  act_comp := fun g f n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact (C.comp_assoc m g f).symm
      | succ _ => rfl
    | negSucc _ => rfl
  act_add := fun f1 f2 n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact C.comp_add_right m f1 f2
      | succ _ => rfl
    | negSucc _ => rfl

/-- A Ch(Z)-bimodule T : D^op x C -> Ch(Z) (written T : C ~~> D). -/
structure ChBimod (C D : LinearCat) where
  leftMod : D.Obj → LeftChMod C
  lact : ∀ {D1 D2 : D.Obj}, (D.Hom D1 D2).Carrier →
    LeftChModHom (leftMod D2) (leftMod D1)
  lact_id : ∀ (d : D.Obj) (c : C.Obj) (n : Int) (m : (((leftMod d).obj c).deg n).Carrier),
    (((lact (D.id d)).app c).f n).toFun m = m
  lact_comp : ∀ {D1 D2 D3 : D.Obj} (g : (D.Hom D2 D3).Carrier) (f : (D.Hom D1 D2).Carrier)
    (c : C.Obj) (n : Int) (m : (((leftMod D3).obj c).deg n).Carrier),
    (((lact (D.comp g f)).app c).f n).toFun m =
    (((lact f).app c).f n).toFun ((((lact g).app c).f n).toFun m)
  lact_add : ∀ {D1 D2 : D.Obj} (u1 u2 : (D.Hom D1 D2).Carrier)
    (c : C.Obj) (n : Int) (m : (((leftMod D2).obj c).deg n).Carrier),
    (((lact ((D.Hom D1 D2).add u1 u2)).app c).f n).toFun m =
    (((leftMod D1).obj c).deg n).add
      ((((lact u1).app c).f n).toFun m)
      ((((lact u2).app c).f n).toFun m)

/-- Degree-k element of the canonical dual complex Hom_{C-Mod}(M, C(c0, -)[0]):
    a C-linear natural family eta_X : M(X)^{-k} -> C(c0, X). -/
structure DualElem {C : LinearCat} (M : LeftChMod C) (c0 : C.Obj) (k : Int) where
  app : ∀ X : C.Obj, AbHom ((M.obj X).deg (-k)) (C.Hom c0 X)
  nat : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier) (m : ((M.obj X).deg (-k)).Carrier),
    (app Y).toFun ((M.act f (-k)).toFun m) = C.comp f ((app X).toFun m)

/-- Abelian group structure on DualElem M c0 k. -/
def dualElemAb {C : LinearCat} (M : LeftChMod C) (c0 : C.Obj) (k : Int) : AbGroup where
  Carrier := DualElem M c0 k
  zero := {
    app := fun X => {
      toFun := fun _ => (C.Hom c0 X).zero
      map_add := fun _ _ => ((C.Hom c0 X).zero_add _).symm
    }
    nat := fun {X Y} f _ => by
      dsimp only
      have h1 := C.comp_add_right f (C.Hom c0 X).zero (C.Hom c0 X).zero
      rw [(C.Hom c0 X).zero_add] at h1
      have h2 := congrArg ((C.Hom c0 Y).add ((C.Hom c0 Y).neg (C.comp f (C.Hom c0 X).zero))) h1
      rw [(C.Hom c0 Y).add_left_neg, ← (C.Hom c0 Y).add_assoc, (C.Hom c0 Y).add_left_neg,
          (C.Hom c0 Y).zero_add] at h2
      exact h2
  }
  add := fun e1 e2 => {
    app := fun X => {
      toFun := fun m => (C.Hom c0 X).add ((e1.app X).toFun m) ((e2.app X).toFun m)
      map_add := fun m1 m2 => by
        rw [(e1.app X).map_add, (e2.app X).map_add]
        simp only [(C.Hom c0 X).add_assoc]
        apply congrArg ((C.Hom c0 X).add _)
        rw [← (C.Hom c0 X).add_assoc, (C.Hom c0 X).add_comm ((e1.app X).toFun m2),
            (C.Hom c0 X).add_assoc]
    }
    nat := fun f m => by dsimp only; rw [e1.nat f m, e2.nat f m, C.comp_add_right]
  }
  neg := fun e => {
    app := fun X => {
      toFun := fun m => (C.Hom c0 X).neg ((e.app X).toFun m)
      map_add := fun m1 m2 => by
        rw [(e.app X).map_add]
        have hsum : (C.Hom c0 X).add
            ((C.Hom c0 X).add ((C.Hom c0 X).neg ((e.app X).toFun m1))
                              ((C.Hom c0 X).neg ((e.app X).toFun m2)))
            ((C.Hom c0 X).add ((e.app X).toFun m1) ((e.app X).toFun m2)) = (C.Hom c0 X).zero := by
          rw [(C.Hom c0 X).add_assoc, ← (C.Hom c0 X).add_assoc ((C.Hom c0 X).neg ((e.app X).toFun m2)),
              (C.Hom c0 X).add_comm ((C.Hom c0 X).neg ((e.app X).toFun m2)) ((e.app X).toFun m1),
              (C.Hom c0 X).add_assoc ((e.app X).toFun m1), (C.Hom c0 X).add_left_neg,
              (C.Hom c0 X).add_zero, (C.Hom c0 X).add_left_neg]
        have h1 := congrArg ((C.Hom c0 X).add
            ((C.Hom c0 X).neg ((C.Hom c0 X).add ((e.app X).toFun m1) ((e.app X).toFun m2)))) hsum
        rw [(C.Hom c0 X).add_zero, (C.Hom c0 X).add_comm, (C.Hom c0 X).add_assoc,
            (C.Hom c0 X).add_comm ((C.Hom c0 X).add ((e.app X).toFun m1) ((e.app X).toFun m2)),
            (C.Hom c0 X).add_left_neg, (C.Hom c0 X).add_zero] at h1
        exact h1.symm
    }
    nat := fun {X Y} f m => by
      dsimp only
      rw [e.nat f m]
      have hz : C.comp f (C.Hom c0 X).zero = (C.Hom c0 Y).zero := by
        have h1 := C.comp_add_right f (C.Hom c0 X).zero (C.Hom c0 X).zero
        rw [(C.Hom c0 X).zero_add] at h1
        have h2 := congrArg ((C.Hom c0 Y).add ((C.Hom c0 Y).neg (C.comp f (C.Hom c0 X).zero))) h1
        rw [(C.Hom c0 Y).add_left_neg, ← (C.Hom c0 Y).add_assoc, (C.Hom c0 Y).add_left_neg,
            (C.Hom c0 Y).zero_add] at h2
        exact h2.symm
      have hsum : (C.Hom c0 Y).add (C.comp f ((C.Hom c0 X).neg ((e.app X).toFun m)))
          (C.comp f ((e.app X).toFun m)) = (C.Hom c0 Y).zero := by
        rw [← C.comp_add_right, (C.Hom c0 X).add_left_neg, hz]
      have h1 := congrArg ((C.Hom c0 Y).add ((C.Hom c0 Y).neg (C.comp f ((e.app X).toFun m)))) hsum
      rw [(C.Hom c0 Y).add_zero, (C.Hom c0 Y).add_comm, (C.Hom c0 Y).add_assoc,
          (C.Hom c0 Y).add_comm (C.comp f ((e.app X).toFun m)),
          (C.Hom c0 Y).add_left_neg, (C.Hom c0 Y).add_zero] at h1
      exact h1.symm
  }
  add_assoc := fun a b c => by
    cases a; cases b; cases c; congr 1; funext X; congr 1; funext m; exact (C.Hom c0 X).add_assoc _ _ _
  zero_add := fun a => by
    cases a; congr 1; funext X; congr 1; funext m; exact (C.Hom c0 X).zero_add _
  add_zero := fun a => by
    cases a; congr 1; funext X; congr 1; funext m; exact (C.Hom c0 X).add_zero _
  add_left_neg := fun a => by
    cases a; congr 1; funext X; congr 1; funext m; exact (C.Hom c0 X).add_left_neg _
  add_comm := fun a b => by
    cases a; cases b; congr 1; funext X; congr 1; funext m; exact (C.Hom c0 X).add_comm _ _

/-- Canonical dual cochain complex Hom_{C-Mod}(M, C(c0, -)[0]). -/
def dualCplx {C : LinearCat} (M : LeftChMod C) (c0 : C.Obj) : ChainCplx where
  deg := fun k => dualElemAb M c0 k
  d := fun k => {
    toFun := fun eta => {
      app := fun X => {
        toFun := fun m =>
          (eta.app X).toFun ((by omega : -(k + 1) + 1 = -k) ▸ ((M.obj X).d (-(k + 1))).toFun m)
        map_add := fun m1 m2 => by
          have h1 : ((M.obj X).d (-(k + 1))).toFun (((M.obj X).deg (-(k + 1))).add m1 m2) =
            ((M.obj X).deg (-(k + 1) + 1)).add (((M.obj X).d (-(k + 1))).toFun m1)
                                               (((M.obj X).d (-(k + 1))).toFun m2) :=
            ((M.obj X).d (-(k + 1))).map_add m1 m2
          rw [h1]
          have hcast : ∀ {a b : Int} (heq : a = b) (u v : ((M.obj X).deg a).Carrier),
              heq ▸ (((M.obj X).deg a).add u v) =
              ((M.obj X).deg b).add (heq ▸ u) (heq ▸ v) := by
            intro a b heq u v; cases heq; rfl
          rw [hcast (by omega : -(k + 1) + 1 = -k), (eta.app X).map_add]
      }
      nat := fun {X Y} f m => by
        dsimp only
        have hact := M.act_d f (-(k + 1)) m
        have hcast : ∀ {a b : Int} (heq : a = b) (u : ((M.obj X).deg a).Carrier),
            (M.act f b).toFun (heq ▸ u) = heq ▸ ((M.act f a).toFun u) := by
          intro a b heq u; cases heq; rfl
        rw [← eta.nat f, hcast (by omega : -(k + 1) + 1 = -k), hact]
    }
    map_add := fun _ _ => rfl
  }
  d_sq := fun k eta => by
    dsimp only [dualElemAb]
    congr 1; funext X; congr 1; funext m
    have hsq : ∀ {a b c : Int} (h1 : a + 1 = b) (h2 : b + 1 = c) (u : ((M.obj X).deg a).Carrier),
        h2 ▸ ((M.obj X).d b).toFun (h1 ▸ ((M.obj X).d a).toFun u) = ((M.obj X).deg c).zero := by
      intro a b c h1 h2 u; cases h1; cases h2; exact (M.obj X).d_sq a u
    have h0 := hsq (by omega : -((k + 1) + 1) + 1 = -(k + 1)) (by omega : -(k + 1) + 1 = -k) m
    have hz : (eta.app X).toFun ((M.obj X).deg (-k)).zero = (C.Hom c0 X).zero := by
      have ha := (eta.app X).map_add ((M.obj X).deg (-k)).zero ((M.obj X).deg (-k)).zero
      rw [((M.obj X).deg (-k)).zero_add] at ha
      have h2 := congrArg ((C.Hom c0 X).add ((C.Hom c0 X).neg ((eta.app X).toFun ((M.obj X).deg (-k)).zero))) ha
      rw [(C.Hom c0 X).add_left_neg, ← (C.Hom c0 X).add_assoc, (C.Hom c0 X).add_left_neg,
          (C.Hom c0 X).zero_add] at h2
      exact h2.symm
    change (eta.app X).toFun _ = (C.Hom c0 X).zero
    rw [h0, hz]

/-- Right C-module T^vee(-, d) = Hom_{C-Mod}(T(d, -), C(-, -)[0]) for fixed d : D. -/
def dualRightMod {C D : LinearCat} (T : ChBimod C D) (d : D.Obj) : RightChMod C where
  obj := fun c => dualCplx (T.leftMod d) c
  act := fun {c1 c2} f k => {
    toFun := fun eta => {
      app := fun X => {
        toFun := fun m => C.comp ((eta.app X).toFun m) f
        map_add := fun m1 m2 => by rw [(eta.app X).map_add, C.comp_add_left]
      }
      nat := fun g m => by dsimp only; rw [eta.nat g m, C.comp_assoc]
    }
    map_add := fun e1 e2 => by
      dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_add_left _ _ f
  }
  act_d := fun _ _ _ => rfl
  act_id := fun c k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_id _
  act_comp := fun g f k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact (C.comp_assoc _ _ _).symm
  act_add := fun f1 f2 k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_add_right _ f1 f2

/-- Main theorem of MathOverflow 203817 (Comparing right and left quasi-representable bimodules):
    (1) Classical Set-profunctor case: if T : D^op x C -> Set is left representable
        by G : D -> C, then T^vee(c, d) = Nat_C(T(d, -), C(c, -)) is canonically
        right representable via the explicit two-sided inverse Yoneda evaluation map
        dualProfEval, and G extends to a functor D -> C making T(d, c) ~= C(G(d), c)
        natural in both variables.
    (2) Enriched Ch(Z) case: if a Ch(Z)-bimodule T : D^op x C -> Ch(Z) is homotopy
        left quasi-representable at d by gd (T(d, -) ~= C(gd, -)[0] via a chain
        homotopy equivalence), then its canonical dual right C-module
        T^vee(-, d) = Hom_{C-Mod}(T(d, -), C(-, -)[0]) is homotopy right
        quasi-representable by the same gd (T^vee(-, d) ~= C(-, gd)[0]).
    (3) Non-degenerate positive and negative witnesses:
        (a) a non-strictly-representable, homotopy left quasi-representable
            Ch(Z)-bimodule whose dual is homotopy right quasi-representable;
        (b) a quasi-isomorphic (non-cofibrant) Ch(Z)-bimodule T over Z whose
            naive underived dual T^vee has a non-zero 2-torsion class in H^0
            obstructing any isomorphism H^0(T^vee) ~= H^0(Z[0]). -/
theorem main :
    -- (1) Classical Set-profunctor left-to-right representability & functoriality of G
    (∀ (C D : SmallCat) (T : Profunctor C D) (R : LeftRepData T),
      (∀ (d : D.Obj), ∃ (inv : ∀ c : C.Obj, C.Hom c (R.repObj d) → (dualProfunctor T).val c d),
        (∀ (c : C.Obj) (eta : (dualProfunctor T).val c d), inv c (dualProfEval R c d eta) = eta) ∧
        (∀ (c : C.Obj) (f : C.Hom c (R.repObj d)), dualProfEval R c d (inv c f) = f) ∧
        (∀ {c1 c2 : C.Obj} (v : C.Hom c1 c2) (eta : (dualProfunctor T).val c2 d),
          dualProfEval R c1 d ((dualProfunctor T).lmap v eta) = C.comp (dualProfEval R c2 d eta) v)) ∧
      (∃ (G : CatFunctor D C) (hobj : ∀ d : D.Obj, G.obj d = R.repObj d),
        ∀ {d1 d2 : D.Obj} (u : D.Hom d1 d2) (c : C.Obj) (x : T.val d2 c),
          R.toHom d1 c (T.lmap u x) =
          C.comp (R.toHom d2 c x) (hobj d2 ▸ hobj d1 ▸ G.map u))) ∧
    -- (2) Enriched Ch(Z) case: homotopy left quasi-representable => dual is homotopy right quasi-representable
    (∀ (C D : LinearCat) (T : ChBimod C D) (d : D.Obj) (gd : C.Obj),
      Nonempty (LeftChModHtpyEquiv (T.leftMod d) (repLeftChMod C gd)) →
      Nonempty (RightChModHtpyEquiv (dualRightMod T d) (repRightChMod C gd))) ∧
    -- (3a) Positive witness: non-strictly-representable homotopy left quasi-representable bimodule
    (∃ (C D : LinearCat) (T : ChBimod C D) (c0 : C.Obj) (d0 : D.Obj),
      Nonempty (LeftChModHtpyEquiv (T.leftMod d0) (repLeftChMod C c0)) ∧
      Nonempty (RightChModHtpyEquiv (dualRightMod T d0) (repRightChMod C c0)) ∧
      (∃ x : (((T.leftMod d0).obj c0).deg 1).Carrier,
        x ≠ (((T.leftMod d0).obj c0).deg 1).zero)) ∧
    -- (3b) Negative witness: quasi-isomorphic non-cofibrant T whose naive dual has non-zero 2-torsion in H^0
    (∃ (C D : LinearCat) (T : ChBimod C D) (c0 : C.Obj) (d0 : D.Obj)
      (iota : ChainMap ((repLeftChMod C c0).obj c0) ((T.leftMod d0).obj c0)),
      IsQuasiIso iota ∧
      (∃ z : (((dualRightMod T d0).obj c0).deg 0).Carrier,
        IsCocycle ((dualRightMod T d0).obj c0) 0 z ∧
        ¬ IsCoboundary ((dualRightMod T d0).obj c0) 0 z ∧
        IsCoboundary ((dualRightMod T d0).obj c0) 0
          ((((dualRightMod T d0).obj c0).deg 0).add z z))) := by
  sorry

end OMA.S_mo_203817
