import Mathlib.Init

/-!
# MathOverflow 225295: Non-Algebraic Tensor Products for Algebraic Triangulated Categories

Formalizes the first-principles algebraic vs. topological obstructions answering MO-225295
("Do there exist 'non-algebraic tensor products' for 'algebraic' triangulated categories?"):

1. **Universal DG-Cone Annihilation (Schwede's Obstruction)**: In every DG-category `C`
   enriched over cochain complexes of abelian groups, for every object `X`, every `n : Int`,
   and every DG-cone `Z = Cone(n • id_X)`, the endomorphism `n • id_Z` is null-homotopic
   (a coboundary in `End_C^0(Z)`), witnessed by the explicit degree `-1` homotopy `j ∘ p`.
2. **Universal Graded Eckmann-Hilton for DG-Monoidal Enhancements**: In every DG-monoidal
   category `(M, ⊗, 1)`, the graded endomorphism complex `End_M(1)` is strictly
   graded-commutative (`f ∘ g = (-1)^{|f||g|} g ∘ f`). Consequently, whenever `M` has
   characteristic `2` (`2 • id_1` is a coboundary), the cohomology ring `H^*(End_M(1))`
   is strictly commutative.
3. **Concrete Morava `K(n)_*` DG-Monoidal Enhancement**: For every height `n ≥ 1`, the
   graded field `K(n)_* = F_2[v_n, v_n^{-1}]` (`|v_n| = 2(2^n - 1)`) realizes a concrete
   characteristic-`2` DG-monoidal category whose unit endomorphism cohomology has a nonzero
   class in degree `2(2^n - 1)`.
4. **Concrete Non-Algebraic Obstructions**:
   - (a) The mod-`2` Moore endomorphism ring `Z/4` (where `2 • 1 ≠ 0`) cannot embed into
     `H^*(End_C(Cone(2 • id_X)))` for any DG-category `C`.
   - (b) The non-commutative characteristic-`2` graded algebra `M_2(K(n)_*)` cannot embed
     into `H^*(End_M(1))` for any characteristic-`2` DG-monoidal category `M`.
-/

namespace OMA.S_mo_225295

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction in an abelian group. -/
def AbGroup.sub (A : AbGroup) (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

/-- Natural-number scalar multiplication in an abelian group. -/
def AbGroup.nsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | k + 1, x => A.add x (A.nsmul k x)

/-- Integer scalar multiplication in an abelian group. -/
def AbGroup.zsmul (A : AbGroup) : Int → A.Carrier → A.Carrier
  | Int.ofNat k, x => A.nsmul k x
  | Int.negSucc k, x => A.neg (A.nsmul (k + 1) x)

/-- Restrict an abelian group `A` to a subgroup equal to `A` when `P` holds and `0` otherwise. -/
abbrev subAbGroup (A : AbGroup) (P : Prop) : AbGroup where
  Carrier := { x : A.Carrier // P ∨ x = A.zero }
  zero := ⟨A.zero, Or.inr rfl⟩
  add x y := ⟨A.add x.1 y.1, by
    rcases x.2 with hx | hx
    · exact Or.inl hx
    · rcases y.2 with hy | hy
      · exact Or.inl hy
      · exact Or.inr (by rw [hx, hy, A.add_zero])⟩
  neg x := ⟨A.neg x.1, by
    rcases x.2 with hx | hx
    · exact Or.inl hx
    · refine Or.inr ?_
      have h0 : A.neg A.zero = A.zero := by
        have h1 := A.add_left_neg A.zero
        rw [A.add_zero] at h1
        exact h1
      rw [hx, h0]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_zero x := Subtype.ext (A.add_zero x.1)
  add_left_neg x := Subtype.ext (A.add_left_neg x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  fn : A.Carrier → B.Carrier
  map_zero : fn A.zero = B.zero
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)
  map_neg : ∀ x, fn (A.neg x) = B.neg (fn x)

/-- Transport along an integer degree equality in a `Z`-graded abelian group. -/
def dCast {F : Int → AbGroup} {i j : Int} (h : i = j) (x : (F i).Carrier) : (F j).Carrier :=
  h ▸ x

/-- The Koszul sign `(-1)^n ∈ Z` for `n ∈ Z`. -/
def signZ (n : Int) : Int :=
  if n % 2 = 0 then 1 else -1

/-- A `Z`-graded cochain complex of abelian groups with differential of degree `+1`. -/
structure ChZ where
  deg : Int → AbGroup
  d : (n : Int) → AbHom (deg n) (deg (n + 1))
  d_sq : ∀ (n : Int) (x : (deg n).Carrier),
    (d (n + 1)).fn ((d n).fn x) = (deg ((n + 1) + 1)).zero

/-- Cocycle predicate in degree `n`. -/
def IsCocycle (C : ChZ) (n : Int) (x : (C.deg n).Carrier) : Prop :=
  (C.d n).fn x = (C.deg (n + 1)).zero

/-- Coboundary predicate in degree `n`. -/
def IsCoboundary (C : ChZ) (n : Int) (x : (C.deg n).Carrier) : Prop :=
  ∃ y : (C.deg (n - 1)).Carrier,
    dCast (F := C.deg) (show (n - 1) + 1 = n by omega) ((C.d (n - 1)).fn y) = x

/-- Cohomological equality in degree `n`: difference is a coboundary. -/
def CohomEq (C : ChZ) (n : Int) (x y : (C.deg n).Carrier) : Prop :=
  IsCoboundary C n ((C.deg n).sub x y)

/-- A differential-graded category enriched over `ChZ`. -/
structure DGCat where
  Obj : Type
  Hom : Obj → Obj → ChZ
  id : ∀ X, ((Hom X X).deg 0).Carrier
  comp : ∀ {X Y Z : Obj} (p q : Int),
    ((Hom Y Z).deg p).Carrier → ((Hom X Y).deg q).Carrier → ((Hom X Z).deg (p + q)).Carrier
  comp_zero_left : ∀ {X Y Z} (p q : Int) (f : ((Hom X Y).deg q).Carrier),
    comp p q ((Hom Y Z).deg p).zero f = ((Hom X Z).deg (p + q)).zero
  comp_zero_right : ∀ {X Y Z} (p q : Int) (g : ((Hom Y Z).deg p).Carrier),
    comp p q g ((Hom X Y).deg q).zero = ((Hom X Z).deg (p + q)).zero
  comp_add_left : ∀ {X Y Z} (p q : Int) (g1 g2 : ((Hom Y Z).deg p).Carrier)
      (f : ((Hom X Y).deg q).Carrier),
    comp p q (((Hom Y Z).deg p).add g1 g2) f =
      ((Hom X Z).deg (p + q)).add (comp p q g1 f) (comp p q g2 f)
  comp_add_right : ∀ {X Y Z} (p q : Int) (g : ((Hom Y Z).deg p).Carrier)
      (f1 f2 : ((Hom X Y).deg q).Carrier),
    comp p q g (((Hom X Y).deg q).add f1 f2) =
      ((Hom X Z).deg (p + q)).add (comp p q g f1) (comp p q g f2)
  comp_neg_left : ∀ {X Y Z} (p q : Int) (g : ((Hom Y Z).deg p).Carrier)
      (f : ((Hom X Y).deg q).Carrier),
    comp p q (((Hom Y Z).deg p).neg g) f = ((Hom X Z).deg (p + q)).neg (comp p q g f)
  comp_neg_right : ∀ {X Y Z} (p q : Int) (g : ((Hom Y Z).deg p).Carrier)
      (f : ((Hom X Y).deg q).Carrier),
    comp p q g (((Hom X Y).deg q).neg f) = ((Hom X Z).deg (p + q)).neg (comp p q g f)
  comp_assoc : ∀ {W X Y Z} (p q r : Int)
      (h : ((Hom Y Z).deg p).Carrier) (g : ((Hom X Y).deg q).Carrier)
      (f : ((Hom W X).deg r).Carrier),
    dCast (F := (Hom W Z).deg) (Int.add_assoc p q r)
      (comp (p + q) r (comp p q h g) f) = comp p (q + r) h (comp q r g f)
  id_comp : ∀ {X Y} (q : Int) (f : ((Hom X Y).deg q).Carrier),
    dCast (F := (Hom X Y).deg) (Int.zero_add q) (comp 0 q (id Y) f) = f
  comp_id : ∀ {X Y} (p : Int) (f : ((Hom X Y).deg p).Carrier),
    dCast (F := (Hom X Y).deg) (Int.add_zero p) (comp p 0 f (id X)) = f
  d_id : ∀ X, ((Hom X X).d 0).fn (id X) = ((Hom X X).deg 1).zero
  d_comp : ∀ {X Y Z} (p q : Int) (g : ((Hom Y Z).deg p).Carrier) (f : ((Hom X Y).deg q).Carrier),
    ((Hom X Z).d (p + q)).fn (comp p q g f) =
      ((Hom X Z).deg ((p + q) + 1)).add
        (dCast (F := (Hom X Z).deg) (Int.add_right_comm p 1 q)
          (comp (p + 1) q (((Hom Y Z).d p).fn g) f))
        (dCast (F := (Hom X Z).deg) (Int.add_assoc p q 1).symm
          (((Hom X Z).deg (p + (q + 1))).zsmul (signZ p)
            (comp p (q + 1) g (((Hom X Y).d q).fn f))))

/-- Bondal-Kapranov mapping cone data `Z = Cone(f)` for a closed degree-`0` morphism `f : X -> Y`
    in a DG-category `C`. -/
structure DGConeData (C : DGCat) {X Y : C.Obj} (f : ((C.Hom X Y).deg 0).Carrier) where
  coneObj : C.Obj
  inc : ((C.Hom Y coneObj).deg 0).Carrier
  proj : ((C.Hom coneObj Y).deg 0).Carrier
  sInc : ((C.Hom X coneObj).deg (-1)).Carrier
  sProj : ((C.Hom coneObj X).deg 1).Carrier
  decomp_id :
    ((C.Hom coneObj coneObj).deg 0).add
      (dCast (F := (C.Hom coneObj coneObj).deg) (Int.add_zero 0) (C.comp 0 0 inc proj))
      (dCast (F := (C.Hom coneObj coneObj).deg) (show (-1 : Int) + 1 = 0 by omega)
        (C.comp (-1) 1 sInc sProj)) =
    C.id coneObj
  d_sInc :
    dCast (F := (C.Hom X coneObj).deg) (show (-1 : Int) + 1 = 0 by omega)
      (((C.Hom X coneObj).d (-1)).fn sInc) =
    dCast (F := (C.Hom X coneObj).deg) (Int.add_zero 0) (C.comp 0 0 inc f)
  d_proj :
    dCast (F := (C.Hom coneObj Y).deg) (Int.zero_add 1)
      (((C.Hom coneObj Y).d 0).fn proj) =
    ((C.Hom coneObj Y).deg 1).neg
      (dCast (F := (C.Hom coneObj Y).deg) (Int.zero_add 1) (C.comp 0 1 f sProj))

/-- A DG-monoidal category: a DG-category equipped with a DG-bifunctor `⊗` obeying the
    Koszul interchange law and a monoidal unit `1` with `1 ⊗ 1 ≅ 1`. -/
structure DGMonCat where
  toDGCat : DGCat
  unit : toDGCat.Obj
  tensorObj : toDGCat.Obj → toDGCat.Obj → toDGCat.Obj
  tensorHom : ∀ {X X' Y Y' : toDGCat.Obj} (p q : Int),
    ((toDGCat.Hom X X').deg p).Carrier →
    ((toDGCat.Hom Y Y').deg q).Carrier →
    ((toDGCat.Hom (tensorObj X Y) (tensorObj X' Y')).deg (p + q)).Carrier
  interchange : ∀ {X X' X'' Y Y' Y'' : toDGCat.Obj} (p' q' p q : Int)
      (f' : ((toDGCat.Hom X' X'').deg p').Carrier)
      (g' : ((toDGCat.Hom Y' Y'').deg q').Carrier)
      (f : ((toDGCat.Hom X X').deg p).Carrier)
      (g : ((toDGCat.Hom Y Y').deg q).Carrier),
    dCast (F := (toDGCat.Hom (tensorObj X Y) (tensorObj X'' Y'')).deg)
      (show (p' + q') + (p + q) = (p' + p) + (q' + q) by omega)
      (toDGCat.comp (p' + q') (p + q) (tensorHom p' q' f' g') (tensorHom p q f g)) =
    ((toDGCat.Hom (tensorObj X Y) (tensorObj X'' Y'')).deg ((p' + p) + (q' + q))).zsmul
      (signZ (q' * p))
      (tensorHom (p' + p) (q' + q) (toDGCat.comp p' p f' f) (toDGCat.comp q' q g' g))
  unitIso : ((toDGCat.Hom (tensorObj unit unit) unit).deg 0).Carrier
  unitIsoInv : ((toDGCat.Hom unit (tensorObj unit unit)).deg 0).Carrier
  unit_iso_inv_comp :
    dCast (F := (toDGCat.Hom (tensorObj unit unit) (tensorObj unit unit)).deg) (Int.add_zero 0)
      (toDGCat.comp 0 0 unitIsoInv unitIso) = toDGCat.id (tensorObj unit unit)
  unit_left_conj : ∀ (p : Int) (f : ((toDGCat.Hom unit unit).deg p).Carrier),
    dCast (F := (toDGCat.Hom unit unit).deg) (show (0 + (p + 0)) + 0 = p by omega)
      (toDGCat.comp (0 + (p + 0)) 0
        (toDGCat.comp 0 (p + 0) unitIso (tensorHom p 0 f (toDGCat.id unit)))
        unitIsoInv) = f
  unit_right_conj : ∀ (q : Int) (g : ((toDGCat.Hom unit unit).deg q).Carrier),
    dCast (F := (toDGCat.Hom unit unit).deg) (show (0 + (0 + q)) + 0 = q by omega)
      (toDGCat.comp (0 + (0 + q)) 0
        (toDGCat.comp 0 (0 + q) unitIso (tensorHom 0 q (toDGCat.id unit) g))
        unitIsoInv) = g

/-- A `Z`-graded associative unital ring. -/
structure GradedRing where
  deg : Int → AbGroup
  one : (deg 0).Carrier
  mul : (p q : Int) → (deg p).Carrier → (deg q).Carrier → (deg (p + q)).Carrier
  mul_add_left : ∀ p q a b c,
    mul p q ((deg p).add a b) c = (deg (p + q)).add (mul p q a c) (mul p q b c)
  mul_add_right : ∀ p q a b c,
    mul p q a ((deg q).add b c) = (deg (p + q)).add (mul p q a b) (mul p q a c)
  mul_assoc : ∀ p q r a b c,
    dCast (F := deg) (Int.add_assoc p q r) (mul (p + q) r (mul p q a b) c) =
      mul p (q + r) a (mul q r b c)
  one_mul : ∀ q a, dCast (F := deg) (Int.zero_add q) (mul 0 q one a) = a
  mul_one : ∀ p a, dCast (F := deg) (Int.add_zero p) (mul p 0 a one) = a

/-- A graded ring homomorphism from `R` into `H^*(End_C(X))` that is injective on cohomology. -/
structure GradedRingEmbedCohom (C : DGCat) (X : C.Obj) (R : GradedRing) where
  toZ : (p : Int) → (R.deg p).Carrier → ((C.Hom X X).deg p).Carrier
  is_cocycle : ∀ p r, IsCocycle (C.Hom X X) p (toZ p r)
  map_one : CohomEq (C.Hom X X) 0 (toZ 0 R.one) (C.id X)
  map_add : ∀ p a b,
    CohomEq (C.Hom X X) p (toZ p ((R.deg p).add a b))
      (((C.Hom X X).deg p).add (toZ p a) (toZ p b))
  map_sub : ∀ p a b,
    CohomEq (C.Hom X X) p (toZ p ((R.deg p).sub a b))
      (((C.Hom X X).deg p).sub (toZ p a) (toZ p b))
  map_mul : ∀ p q a b,
    CohomEq (C.Hom X X) (p + q) (toZ (p + q) (R.mul p q a b))
      (C.comp p q (toZ p a) (toZ q b))
  reflect_coboundary : ∀ p a,
    IsCoboundary (C.Hom X X) p (toZ p a) → a = (R.deg p).zero

/-- The degree of the Morava `K(n)` periodicity generator `v_n`: `|v_n| = 2(2^n - 1)`. -/
def moravaPeriod (n : Nat) : Int :=
  2 * ((2 ^ n : Nat) - 1 : Int)

/-- The `Z/4` abelian group (`Fin 4`) modeling the degree-`0` endomorphism ring of the
    mod-`2` Moore spectrum `M(2)`. -/
abbrev zmod4AbGroup : AbGroup where
  Carrier := Fin 4
  zero := ⟨0, by decide⟩
  add x y := ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg x := ⟨(4 - x.val % 4) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc x y z := by
    apply Fin.ext; change ((x.val + y.val) % 4 + z.val) % 4 = (x.val + (y.val + z.val) % 4) % 4; omega
  zero_add x := by apply Fin.ext; change (0 + x.val) % 4 = x.val; omega
  add_zero x := by apply Fin.ext; change (x.val + 0) % 4 = x.val; omega
  add_left_neg x := by apply Fin.ext; change ((4 - x.val % 4) % 4 + x.val) % 4 = 0; omega
  add_comm x y := by apply Fin.ext; change (x.val + y.val) % 4 = (y.val + x.val) % 4; omega

/-- The graded ring `Z/4` concentrated in degree `0`. -/
abbrev zmod4GradedRing : GradedRing where
  deg n := subAbGroup zmod4AbGroup (n = 0)
  one := ⟨⟨1, by decide⟩, Or.inl rfl⟩
  mul p q a b := ⟨⟨(a.1.val * b.1.val) % 4, Nat.mod_lt _ (by decide)⟩, by
    rcases a.2 with hp | ha
    · rcases b.2 with hq | hb
      · exact Or.inl (by omega)
      · exact Or.inr (by apply Fin.ext; have h : b.1.val = 0 := congrArg Fin.val hb; simp [h])
    · exact Or.inr (by apply Fin.ext; have h : a.1.val = 0 := congrArg Fin.val ha; simp [h])⟩
  mul_add_left _ _ a b c := by
    apply Subtype.ext; apply Fin.ext
    change (((a.1.val + b.1.val) % 4) * c.1.val) % 4 = ((a.1.val * c.1.val) % 4 + (b.1.val * c.1.val) % 4) % 4
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]
  mul_add_right _ _ a b c := by
    apply Subtype.ext; apply Fin.ext
    change (a.1.val * ((b.1.val + c.1.val) % 4)) % 4 = ((a.1.val * b.1.val) % 4 + (a.1.val * c.1.val) % 4) % 4
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  mul_assoc p q r a b c := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subAbGroup zmod4AbGroup (i = 0)).Carrier),
        (dCast (F := fun k => subAbGroup zmod4AbGroup (k = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext; rw [hval (Int.add_assoc p q r)]; apply Fin.ext
    change (((a.1.val * b.1.val) % 4) * c.1.val) % 4 = (a.1.val * ((b.1.val * c.1.val) % 4)) % 4
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul q a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subAbGroup zmod4AbGroup (i = 0)).Carrier),
        (dCast (F := fun k => subAbGroup zmod4AbGroup (k = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext; rw [hval (Int.zero_add q)]; apply Fin.ext
    change (1 * a.1.val) % 4 = a.1.val; omega
  mul_one p a := by
    have hval : ∀ {i j : Int} (hij : i = j) (x : (subAbGroup zmod4AbGroup (i = 0)).Carrier),
        (dCast (F := fun k => subAbGroup zmod4AbGroup (k = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext; rw [hval (Int.add_zero p)]; apply Fin.ext
    change (a.1.val * 1) % 4 = a.1.val; omega

/-- `2 x 2` matrices over `F_2` as an abelian group (componentwise `xor`). -/
abbrev mat2F2AbGroup : AbGroup where
  Carrier := (Bool × Bool) × (Bool × Bool)
  zero := ((false, false), (false, false))
  add x y := ((xor x.1.1 y.1.1, xor x.1.2 y.1.2), (xor x.2.1 y.2.1, xor x.2.2 y.2.2))
  neg x := x
  add_assoc x y z := by
    have h : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := fun a b c => by
      cases a <;> cases b <;> cases c <;> rfl
    exact Prod.ext (Prod.ext (h _ _ _) (h _ _ _)) (Prod.ext (h _ _ _) (h _ _ _))
  zero_add x := by
    have h : ∀ a : Bool, xor false a = a := fun a => by cases a <;> rfl
    exact Prod.ext (Prod.ext (h _) (h _)) (Prod.ext (h _) (h _))
  add_zero x := by
    have h : ∀ a : Bool, xor a false = a := fun a => by cases a <;> rfl
    exact Prod.ext (Prod.ext (h _) (h _)) (Prod.ext (h _) (h _))
  add_left_neg x := by
    have h : ∀ a : Bool, xor a a = false := fun a => by cases a <;> rfl
    exact Prod.ext (Prod.ext (h _) (h _)) (Prod.ext (h _) (h _))
  add_comm x y := by
    have h : ∀ a b : Bool, xor a b = xor b a := fun a b => by cases a <;> cases b <;> rfl
    exact Prod.ext (Prod.ext (h _ _) (h _ _)) (Prod.ext (h _ _) (h _ _))

/-- Matrix multiplication of `2 x 2` matrices over `F_2`. -/
def mat2F2Mul (x y : (Bool × Bool) × (Bool × Bool)) : (Bool × Bool) × (Bool × Bool) :=
  ((xor (x.1.1 && y.1.1) (x.1.2 && y.2.1), xor (x.1.1 && y.1.2) (x.1.2 && y.2.2)),
   (xor (x.2.1 && y.1.1) (x.2.2 && y.2.1), xor (x.2.1 && y.1.2) (x.2.2 && y.2.2)))

/-- Graded ring `M_2(K(n)_*) = M_2(F_2)[v_n, v_n^{-1}]` with `|v_n| = moravaPeriod n`:
    a concrete non-commutative characteristic-`2` graded algebra. -/
abbrev mat2MoravaRing (n : Nat) : GradedRing where
  deg k := subAbGroup mat2F2AbGroup (k % moravaPeriod n = 0)
  one := ⟨((true, false), (false, true)), Or.inl (Int.zero_emod (moravaPeriod n))⟩
  mul p q a b := ⟨mat2F2Mul a.1 b.1, by
    rcases a.2 with hp | ha
    · rcases b.2 with hq | hb
      · exact Or.inl (by rw [Int.add_emod, hp, hq]; exact Int.zero_emod _)
      · refine Or.inr ?_
        rw [hb]
        have h : ∀ u v : Bool, xor (u && false) (v && false) = false := fun u v => by
          cases u <;> cases v <;> rfl
        exact Prod.ext (Prod.ext (h _ _) (h _ _)) (Prod.ext (h _ _) (h _ _))
    · refine Or.inr ?_
      rw [ha]
      rfl⟩
  mul_add_left _ _ a b c := by
    apply Subtype.ext
    have h : ∀ a1 a2 b1 b2 c1 c2 : Bool,
        xor ((xor a1 b1) && c1) ((xor a2 b2) && c2) =
        xor (xor (a1 && c1) (a2 && c2)) (xor (b1 && c1) (b2 && c2)) := by
      intro a1 a2 b1 b2 c1 c2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    exact Prod.ext (Prod.ext (h _ _ _ _ _ _) (h _ _ _ _ _ _)) (Prod.ext (h _ _ _ _ _ _) (h _ _ _ _ _ _))
  mul_add_right _ _ a b c := by
    apply Subtype.ext
    have h : ∀ a1 a2 b1 b2 c1 c2 : Bool,
        xor (a1 && (xor b1 c1)) (a2 && (xor b2 c2)) =
        xor (xor (a1 && b1) (a2 && b2)) (xor (a1 && c1) (a2 && c2)) := by
      intro a1 a2 b1 b2 c1 c2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    exact Prod.ext (Prod.ext (h _ _ _ _ _ _) (h _ _ _ _ _ _)) (Prod.ext (h _ _ _ _ _ _) (h _ _ _ _ _ _))
  mul_assoc p q r a b c := by
    have hval : ∀ {i j : Int} (hij : i = j)
        (x : (subAbGroup mat2F2AbGroup (i % moravaPeriod n = 0)).Carrier),
        (dCast (F := fun k => subAbGroup mat2F2AbGroup (k % moravaPeriod n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext
    rw [hval (Int.add_assoc p q r)]
    have h : ∀ a1 a2 b11 b12 b21 b22 c1 c2 : Bool,
        xor (xor (a1 && b11) (a2 && b21) && c1) (xor (a1 && b12) (a2 && b22) && c2) =
        xor (a1 && xor (b11 && c1) (b12 && c2)) (a2 && xor (b21 && c1) (b22 && c2)) := by
      intro a1 a2 b11 b12 b21 b22 c1 c2
      cases a1 <;> cases a2 <;> cases b11 <;> cases b12 <;> cases b21 <;> cases b22 <;>
      cases c1 <;> cases c2 <;> rfl
    exact Prod.ext (Prod.ext (h _ _ _ _ _ _ _ _) (h _ _ _ _ _ _ _ _))
      (Prod.ext (h _ _ _ _ _ _ _ _) (h _ _ _ _ _ _ _ _))
  one_mul q a := by
    have hval : ∀ {i j : Int} (hij : i = j)
        (x : (subAbGroup mat2F2AbGroup (i % moravaPeriod n = 0)).Carrier),
        (dCast (F := fun k => subAbGroup mat2F2AbGroup (k % moravaPeriod n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext; rw [hval (Int.zero_add q)]
    have h1 : ∀ u v : Bool, xor (true && u) (false && v) = u := fun u v => by cases u <;> cases v <;> rfl
    have h2 : ∀ u v : Bool, xor (false && u) (true && v) = v := fun u v => by cases u <;> cases v <;> rfl
    exact Prod.ext (Prod.ext (h1 _ _) (h1 _ _)) (Prod.ext (h2 _ _) (h2 _ _))
  mul_one p a := by
    have hval : ∀ {i j : Int} (hij : i = j)
        (x : (subAbGroup mat2F2AbGroup (i % moravaPeriod n = 0)).Carrier),
        (dCast (F := fun k => subAbGroup mat2F2AbGroup (k % moravaPeriod n = 0)) hij x).1 = x.1 := by
      intro i j hij x; subst hij; rfl
    apply Subtype.ext; rw [hval (Int.add_zero p)]
    have h1 : ∀ u v : Bool, xor (u && true) (v && false) = u := fun u v => by cases u <;> cases v <;> rfl
    have h2 : ∀ u v : Bool, xor (u && false) (v && true) = v := fun u v => by cases u <;> cases v <;> rfl
    exact Prod.ext (Prod.ext (h1 _ _) (h2 _ _)) (Prod.ext (h1 _ _) (h2 _ _))

/-- Main theorem (MO-225295):
    1. Universal DG-cone annihilation: in every DG-category `C`, for every `X`, `n : Int`,
       and `Z = Cone(n • id_X)`, `n • id_Z` is a coboundary in `End_C^0(Z)`.
    2. Universal graded Eckmann-Hilton: in every DG-monoidal category `M`, `End_M(1)` is
       strictly graded-commutative, and when `2 • id_1` is a coboundary, `H^*(End_M(1))`
       is strictly commutative (`CohomEq` between `f ∘ g` and `g ∘ f` for all cocycles).
    3. Concrete Morava `K(n)_*` DG-monoidal enhancement: for every height `n ≥ 1`, there
       exists a characteristic-`2` DG-monoidal category `M` whose unit endomorphism complex
       has a non-coboundary cocycle in degree `moravaPeriod n = 2(2^n - 1)`.
    4. Concrete obstructions:
       - (4a) `zmod4GradedRing` cannot embed into `H^*(End_C(Cone(2 • id_X)))` for any
         DG-category `C`.
       - (4b) For any height `n`, `mat2MoravaRing n` cannot embed into `H^*(End_M(1))`
         for any characteristic-`2` DG-monoidal category `M`. -/
theorem main :
    (∀ (C : DGCat) (X : C.Obj) (n : Int)
        (cone : DGConeData C (((C.Hom X X).deg 0).zsmul n (C.id X))),
      IsCoboundary (C.Hom cone.coneObj cone.coneObj) 0
        (((C.Hom cone.coneObj cone.coneObj).deg 0).zsmul n (C.id cone.coneObj))) ∧
    (∀ (M : DGMonCat) (p q : Int)
        (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
        (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier),
      M.toDGCat.comp p q f g =
        ((M.toDGCat.Hom M.unit M.unit).deg (p + q)).zsmul (signZ (p * q))
          (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
            (M.toDGCat.comp q p g f))) ∧
    (∀ (M : DGMonCat),
      IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
        (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)) →
      ∀ (p q : Int)
        (f : ((M.toDGCat.Hom M.unit M.unit).deg p).Carrier)
        (g : ((M.toDGCat.Hom M.unit M.unit).deg q).Carrier),
      IsCocycle (M.toDGCat.Hom M.unit M.unit) p f →
      IsCocycle (M.toDGCat.Hom M.unit M.unit) q g →
      CohomEq (M.toDGCat.Hom M.unit M.unit) (p + q)
        (M.toDGCat.comp p q f g)
        (dCast (F := (M.toDGCat.Hom M.unit M.unit).deg) (Int.add_comm q p)
          (M.toDGCat.comp q p g f))) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∃ M : DGMonCat,
        IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
          (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)) ∧
        ∃ v : ((M.toDGCat.Hom M.unit M.unit).deg (moravaPeriod n)).Carrier,
          IsCocycle (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v ∧
          ¬ IsCoboundary (M.toDGCat.Hom M.unit M.unit) (moravaPeriod n) v) ∧
    ((∀ (C : DGCat) (X : C.Obj)
        (cone : DGConeData C (((C.Hom X X).deg 0).zsmul 2 (C.id X))),
      ¬ Nonempty (GradedRingEmbedCohom C cone.coneObj zmod4GradedRing)) ∧
     (∀ (n : Nat) (M : DGMonCat),
      IsCoboundary (M.toDGCat.Hom M.unit M.unit) 0
        (((M.toDGCat.Hom M.unit M.unit).deg 0).zsmul 2 (M.toDGCat.id M.unit)) →
      ¬ Nonempty (GradedRingEmbedCohom M.toDGCat M.unit (mat2MoravaRing n)))) := by
  sorry

end OMA.S_mo_225295
