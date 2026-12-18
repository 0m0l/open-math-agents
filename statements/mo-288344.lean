import Mathlib.Logic.Basic

/-!
# General Existence and Uniqueness Theorem for Cup Products

Formalization of `mo-288344` (*General existence theorem for cup products*):
Let `A` be an abelian category equipped with a right-exact additive bifunctor `tA` (`⊗_A`),
let `B` be a preadditive category equipped with a right-exact additive bifunctor `tB` (`⊗_B`),
and let `H` be a cohomological `δ`-functor `A → B`.

Assume that `A` has enough exactness-preserving `⊗_A`-pure `H`-acyclic effacements:
every object `X` of `A` embeds into a short exact sequence `0 → X → E → Q → 0` such that
`H^{n+1}(E) = 0` for all `n`, the sequence remains exact upon tensoring on either side with
any object `Y`, and `E` preserves exactness of every short exact sequence that `X` preserves
on the left. (This holds for group cohomology via coinduction over finite groups or fields,
for sheaf and quasicoherent cohomology over a field, and for exact monoidal abelian
categories with enough injectives.)

Then any natural pairing `φ : H⁰(X) ⊗_B H⁰(Y) → H⁰(X ⊗_A Y)` extends uniquely to a family
of natural transformations `Φ^{p, q} : H^p(X) ⊗_B H^q(Y) → H^{p+q}(X ⊗_A Y)` such that
`Φ^{0, 0} = φ`, `Φ` commutes with the connecting morphisms `δ` in the first variable on
every short exact sequence that stays exact after `- ⊗_A Y`, and `Φ` commutes with `δ` in
the second variable up to the Koszul sign `(-1)^p` on every short exact sequence that stays
exact after `X ⊗_A -`.
-/

namespace OMA.S_mo_288344

/-- A preadditive (`Ab`-enriched) category. -/
structure PreAddCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ {X Y : Obj}, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add zero f = f
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  add_neg_cancel : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z : Obj} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)

/-- Monomorphism in a preadditive category. -/
def IsMono (C : PreAddCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {T : C.Obj} (u : C.Hom T X), C.comp f u = C.zero → u = C.zero

/-- Epimorphism in a preadditive category. -/
def IsEpi (C : PreAddCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {T : C.Obj} (v : C.Hom Y T), C.comp v f = C.zero → v = C.zero

/-- Universal property of a kernel `k : K → X` of `f : X → Y`. -/
def IsKernel (C : PreAddCat) {K X Y : C.Obj} (f : C.Hom X Y) (k : C.Hom K X) : Prop :=
  C.comp f k = C.zero ∧ IsMono C k ∧
    ∀ {T : C.Obj} (u : C.Hom T X), C.comp f u = C.zero → ∃ w : C.Hom T K, C.comp k w = u

/-- Universal property of a cokernel `c : Y → Q` of `f : X → Y`. -/
def IsCokernel (C : PreAddCat) {X Y Q : C.Obj} (f : C.Hom X Y) (c : C.Hom Y Q) : Prop :=
  C.comp c f = C.zero ∧ IsEpi C c ∧
    ∀ {T : C.Obj} (v : C.Hom Y T), C.comp v f = C.zero → ∃ w : C.Hom Q T, C.comp w c = v

/-- An abelian category: preadditive with binary biproducts, kernels, cokernels,
and every monomorphism (resp. epimorphism) is the kernel (resp. cokernel) of its cokernel
(resp. kernel). -/
structure AbelianCat extends PreAddCat where
  biprod : Obj → Obj → Obj
  inl : ∀ {X Y : Obj}, Hom X (biprod X Y)
  inr : ∀ {X Y : Obj}, Hom Y (biprod X Y)
  fst : ∀ {X Y : Obj}, Hom (biprod X Y) X
  snd : ∀ {X Y : Obj}, Hom (biprod X Y) Y
  fst_inl : ∀ {X Y : Obj}, comp (@fst X Y) inl = id X
  snd_inr : ∀ {X Y : Obj}, comp (@snd X Y) inr = id Y
  fst_inr : ∀ {X Y : Obj}, comp (@fst X Y) inr = zero
  snd_inl : ∀ {X Y : Obj}, comp (@snd X Y) inl = zero
  inl_fst_add_inr_snd : ∀ {X Y : Obj},
    add (comp (@inl X Y) fst) (comp (@inr X Y) snd) = id (biprod X Y)
  kerObj : ∀ {X Y : Obj}, Hom X Y → Obj
  kerHom : ∀ {X Y : Obj} (f : Hom X Y), Hom (kerObj f) X
  ker_isKernel : ∀ {X Y : Obj} (f : Hom X Y), IsKernel toPreAddCat f (kerHom f)
  cokerObj : ∀ {X Y : Obj}, Hom X Y → Obj
  cokerHom : ∀ {X Y : Obj} (f : Hom X Y), Hom Y (cokerObj f)
  coker_isCokernel : ∀ {X Y : Obj} (f : Hom X Y), IsCokernel toPreAddCat f (cokerHom f)
  mono_isKernel_of_coker : ∀ {X Y Q : Obj} {f : Hom X Y} {c : Hom Y Q},
    IsMono toPreAddCat f → IsCokernel toPreAddCat f c → IsKernel toPreAddCat c f
  epi_isCokernel_of_ker : ∀ {K X Y : Obj} {g : Hom X Y} {k : Hom K X},
    IsEpi toPreAddCat g → IsKernel toPreAddCat g k → IsCokernel toPreAddCat k g

/-- A short exact sequence `0 → A' → A₀ → A'' → 0` in a preadditive category. -/
structure SES (C : PreAddCat) (A' A0 A'' : C.Obj) where
  i : C.Hom A' A0
  p : C.Hom A0 A''
  ker_i : IsKernel C p i
  coker_p : IsCokernel C i p

/-- A morphism of short exact sequences. -/
structure SESMor (C : PreAddCat) {A' A0 A'' B' B0 B'' : C.Obj}
    (S1 : SES C A' A0 A'') (S2 : SES C B' B0 B'') where
  f' : C.Hom A' B'
  f : C.Hom A0 B0
  f'' : C.Hom A'' B''
  comm_left : C.comp S2.i f' = C.comp f S1.i
  comm_right : C.comp S2.p f = C.comp f'' S1.p

/-- A right-exact additive bifunctor `⊗ : C × C → C`. -/
structure RightExactBifunctor (C : PreAddCat) where
  obj : C.Obj → C.Obj → C.Obj
  map : ∀ {A1 A2 B1 B2 : C.Obj}, C.Hom A1 A2 → C.Hom B1 B2 → C.Hom (obj A1 B1) (obj A2 B2)
  map_id : ∀ (A B : C.Obj), map (C.id A) (C.id B) = C.id (obj A B)
  map_comp : ∀ {A1 A2 A3 B1 B2 B3 : C.Obj}
    (f2 : C.Hom A2 A3) (f1 : C.Hom A1 A2) (g2 : C.Hom B2 B3) (g1 : C.Hom B1 B2),
    map (C.comp f2 f1) (C.comp g2 g1) = C.comp (map f2 g2) (map f1 g1)
  map_add_left : ∀ {A1 A2 B1 B2 : C.Obj} (f1 f2 : C.Hom A1 A2) (g : C.Hom B1 B2),
    map (C.add f1 f2) g = C.add (map f1 g) (map f2 g)
  map_add_right : ∀ {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g1 g2 : C.Hom B1 B2),
    map f (C.add g1 g2) = C.add (map f g1) (map f g2)
  rightExact_left : ∀ {X Y Z W : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    IsCokernel C f g → IsCokernel C (map f (C.id W)) (map g (C.id W))
  rightExact_right : ∀ {X Y Z W : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    IsCokernel C f g → IsCokernel C (map (C.id W) f) (map (C.id W) g)

/-- Exactness of `S ⊗ Y` for a short exact sequence `S` and object `Y`. -/
def IsRightTensorExact (A : AbelianCat) (tA : RightExactBifunctor A.toPreAddCat)
    {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj) : Prop :=
  IsMono A.toPreAddCat (tA.map S.i (A.id Y))

/-- Exactness of `X ⊗ T` for an object `X` and a short exact sequence `T`. -/
def IsLeftTensorExact (A : AbelianCat) (tA : RightExactBifunctor A.toPreAddCat)
    (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'') : Prop :=
  IsMono A.toPreAddCat (tA.map (A.id X) T.i)

/-- The short exact sequence `0 → A' ⊗ Y → A₀ ⊗ Y → A'' ⊗ Y → 0` when `S ⊗ Y` is exact. -/
def tensorRightSES (A : AbelianCat) (tA : RightExactBifunctor A.toPreAddCat)
    {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj)
    (hSY : IsRightTensorExact A tA S Y) :
    SES A.toPreAddCat (tA.obj A' Y) (tA.obj A0 Y) (tA.obj A'' Y) where
  i := tA.map S.i (A.id Y)
  p := tA.map S.p (A.id Y)
  ker_i := A.mono_isKernel_of_coker hSY (tA.rightExact_left S.coker_p)
  coker_p := tA.rightExact_left S.coker_p

/-- The short exact sequence `0 → X ⊗ B' → X ⊗ B₀ → X ⊗ B'' → 0` when `X ⊗ T` is exact. -/
def tensorLeftSES (A : AbelianCat) (tA : RightExactBifunctor A.toPreAddCat)
    (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
    (hXT : IsLeftTensorExact A tA X T) :
    SES A.toPreAddCat (tA.obj X B') (tA.obj X B0) (tA.obj X B'') where
  i := tA.map (A.id X) T.i
  p := tA.map (A.id X) T.p
  ker_i := A.mono_isKernel_of_coker hXT (tA.rightExact_right T.coker_p)
  coker_p := tA.rightExact_right T.coker_p

/-- A cohomological `δ`-functor `H : A → B`. -/
structure DeltaFunctor (A : AbelianCat) (B : PreAddCat) where
  obj : Nat → A.Obj → B.Obj
  map : ∀ (n : Nat) {X Y : A.Obj}, A.Hom X Y → B.Hom (obj n X) (obj n Y)
  map_id : ∀ (n : Nat) (X : A.Obj), map n (A.id X) = B.id (obj n X)
  map_comp : ∀ (n : Nat) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y),
    map n (A.comp g f) = B.comp (map n g) (map n f)
  map_add : ∀ (n : Nat) {X Y : A.Obj} (f g : A.Hom X Y),
    map n (A.add f g) = B.add (map n f) (map n g)
  delta : ∀ (n : Nat) {A' A0 A'' : A.Obj},
    SES A.toPreAddCat A' A0 A'' → B.Hom (obj n A'') (obj (n + 1) A')
  delta_nat : ∀ (n : Nat) {A' A0 A'' B' B0 B'' : A.Obj}
    {S1 : SES A.toPreAddCat A' A0 A''} {S2 : SES A.toPreAddCat B' B0 B''}
    (m : SESMor A.toPreAddCat S1 S2),
    B.comp (delta n S2) (map n m.f'') = B.comp (map (n + 1) m.f') (delta n S1)
  delta_comp_map_p : ∀ (n : Nat) {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A''),
    B.comp (delta n S) (map n S.p) = B.zero
  delta_isCokernel_of_zero : ∀ (n : Nat) {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A''),
    B.id (obj (n + 1) A0) = B.zero → IsCokernel B (map n S.p) (delta n S)

/-- Existence of enough exactness-preserving `⊗_A`-pure `H`-acyclic effacements in `A`. -/
def HasPureEffacements (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (H : DeltaFunctor A B) : Prop :=
  ∀ X : A.Obj, ∃ (E Q : A.Obj) (S : SES A.toPreAddCat X E Q),
    (∀ n : Nat, B.id (H.obj (n + 1) E) = B.zero) ∧
    (∀ Y : A.Obj, IsRightTensorExact A tA S Y ∧ IsLeftTensorExact A tA Y S) ∧
    (∀ {Y' Y Y'' : A.Obj} (T : SES A.toPreAddCat Y' Y Y''),
      IsLeftTensorExact A tA X T → IsLeftTensorExact A tA E T)

/-- Multiplication by `(-1)^p` on morphisms in a preadditive category. -/
def signPow (B : PreAddCat) {X Y : B.Obj} : Nat → B.Hom X Y → B.Hom X Y
  | 0, f => f
  | p + 1, f => B.neg (signPow B p f)

/-- Transport a morphism along an equality of codomain objects. -/
def eqRecHom (B : PreAddCat) {X Y1 Y2 : B.Obj} (h : Y1 = Y2) (f : B.Hom X Y1) : B.Hom X Y2 :=
  h ▸ f

/-- Naturality of a degree-`(0, 0)` pairing `φ : H⁰(X) ⊗_B H⁰(Y) → H⁰(X ⊗_A Y)`. -/
def IsDegreeZeroPairing (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y))) : Prop :=
  ∀ {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
    B.comp (phi X2 Y2) (tB.map (H.map 0 f) (H.map 0 g)) =
      B.comp (H.map 0 (tA.map f g)) (phi X1 Y1)

/-- A family of cup products `Φ^{p, q} : H^p(X) ⊗_B H^q(Y) → H^{p+q}(X ⊗_A Y)` extending `φ`
and compatible with connecting morphisms in both variables (with Koszul sign `(-1)^p` in the
second variable). -/
def IsCupProduct (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (Phi : ∀ (p q : Nat) (X Y : A.Obj),
      B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y))) : Prop :=
  (∀ X Y : A.Obj, Phi 0 0 X Y = phi X Y) ∧
  (∀ (p q : Nat) {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
    B.comp (Phi p q X2 Y2) (tB.map (H.map p f) (H.map q g)) =
      B.comp (H.map (p + q) (tA.map f g)) (Phi p q X1 Y1)) ∧
  (∀ (p q : Nat) {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj)
    (hSY : IsRightTensorExact A tA S Y),
    eqRecHom B (congrArg (fun k => H.obj k (tA.obj A' Y)) (Nat.succ_add p q))
      (B.comp (Phi (p + 1) q A' Y) (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
      B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (Phi p q A'' Y)) ∧
  (∀ (p q : Nat) (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
    (hXT : IsLeftTensorExact A tA X T),
    B.comp (Phi p (q + 1) X B') (tB.map (B.id (H.obj p X)) (H.delta q T)) =
      signPow B p (B.comp (H.delta (p + q) (tensorLeftSES A tA X T hXT)) (Phi p q X B'')))

/-- Main theorem (`mo-288344`): Under exactness-preserving `⊗_A`-pure effaceability, every
natural degree-`(0, 0)` pairing `φ : H⁰(X) ⊗_B H⁰(Y) → H⁰(X ⊗_A Y)` extends uniquely to a
system of cup products `Φ^{p, q} : H^p(X) ⊗_B H^q(Y) → H^{p+q}(X ⊗_A Y)` compatible with
the connecting morphisms in both variables. -/
theorem main :
    ∀ (A : AbelianCat) (B : PreAddCat)
      (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
      (H : DeltaFunctor A B),
      HasPureEffacements A B tA H →
      ∀ (phi : ∀ X Y : A.Obj,
        B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y))),
        IsDegreeZeroPairing A B tA tB H phi →
        ∃ (Phi : ∀ (p q : Nat) (X Y : A.Obj),
          B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y))),
          IsCupProduct A B tA tB H phi Phi ∧
          ∀ (Psi : ∀ (p q : Nat) (X Y : A.Obj),
            B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y))),
            IsCupProduct A B tA tB H phi Psi →
            ∀ (p q : Nat) (X Y : A.Obj), Psi p q X Y = Phi p q X Y := by
  sorry

end OMA.S_mo_288344
