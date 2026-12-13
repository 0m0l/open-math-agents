import Mathlib.Logic.Equiv.Defs

/-!
# Using the Universal Property of Algebraic K-Theory to Recover K_0 and K_1

Formalization of MathOverflow 302658 (*Using the universal property of K-theory*,
https://mathoverflow.net/questions/302658).

Blumberg, Gepner, and Tabuada characterize connective algebraic K-theory as the universal
additive invariant (inverting Morita/weak equivalences, preserving filtered colimits, and
satisfying Waldhausen additivity). The question asks whether this universal property can be
used to reproduce elementary definitions such as the Grothendieck group `K_0` of a category
and `K_1` of a ring.

This statement formalizes all four aspects constructively over `Mathlib.Logic.Equiv.Defs`:
1. **Universal additive invariant and recovery of usual `K_0`**: Defines small Waldhausen
   categories (`WaldCat`), exact functors, natural weak equivalences, exact sequences of
   exact functors, and abelian-group-valued additive invariants (`AdditiveInvariant`).
   Asserts that a universal additive invariant `(U, u₀)` (corepresented at the unit
   Waldhausen category `PointWald`) exists, that the usual Grothendieck group `K_0` exists
   for every `C : WaldCat`, and that **any** universal additive invariant `(U, u₀)` is
   canonically isomorphic to **any** usual Grothendieck group `G` of `C`, sending
   `U(ev_X)(u₀)` to `[X]` for every object `X` of `C`.
2. **Recovery of `K_1(R)` from Waldhausen additivity on automorphisms**: For any associative
   unital ring `R`, compares Whitehead's classical `K_1(R) = colim GL_n(R) / E_n(R)`
   (`IsUsualK1`) with Bass's Waldhausen-additive characterization on automorphisms of finitely
   generated free `R`-modules (`IsAdditiveK1`, imposing composition additivity and block
   upper-triangular additivity). Asserts their existence and canonical isomorphism preserving
   matrix classes.
3. **Non-degenerate positive witnesses**: `U(PointWald) ≅ ℤ` sending `u₀ ↦ 1`, and for
   `F3Ring = ℤ/3ℤ`, `K_1(F3Ring)` is nontrivial (`[-1] ≠ 0`).
4. **Non-degenerate negative witness (necessity of Waldhausen additivity)**: Constructs a
   functorial, weak-equivalence-invariant `PreAdditiveInvariant` that violates Waldhausen
   additivity on a concrete exact sequence of exact functors.
-/

namespace OMA.S_mo_302658

/-! ## Basic Algebraic Structures -/

/-- An abelian group with explicit operations and laws. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Isomorphism of abelian groups. -/
structure AbIso (A B : AbGroup) where
  fwd : AbHom A B
  bwd : AbHom B A
  bwd_fwd : ∀ x, bwd.toFun (fwd.toFun x) = x
  fwd_bwd : ∀ y, fwd.toFun (bwd.toFun y) = y

/-- The additive abelian group of integers `ℤ`. -/
def IntAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

/-- An associative unital ring. -/
structure Ring where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Finite sum indexed by `Fin n` in an additive monoid. -/
def finSum {α : Type} (z : α) (add : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => add (finSum z add (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

/-! ## Waldhausen Categories, Exact Functors, and Additive Invariants -/

/-- A small Waldhausen category with zero object, weak equivalences, and cofibration sequences. -/
structure WaldCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  zeroObj : Obj
  zeroHom : ∀ X Y, Hom X Y
  zero_id : id zeroObj = zeroHom zeroObj zeroObj
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zeroHom X Y) = zeroHom X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroHom Y Z) f = zeroHom X Z
  IsWeq : ∀ {X Y}, Hom X Y → Prop
  weq_id : ∀ X, IsWeq (id X)
  weq_comp : ∀ {X Y Z} {g : Hom Y Z} {f : Hom X Y}, IsWeq g → IsWeq f → IsWeq (comp g f)
  CofSeq : Type
  src : CofSeq → Obj
  mid : CofSeq → Obj
  tgt : CofSeq → Obj
  incl : ∀ s, Hom (src s) (mid s)
  proj : ∀ s, Hom (mid s) (tgt s)
  proj_incl : ∀ s, comp (proj s) (incl s) = zeroHom (src s) (tgt s)
  zeroSeq : CofSeq
  zeroSeq_src : src zeroSeq = zeroObj
  zeroSeq_mid : mid zeroSeq = zeroObj
  zeroSeq_tgt : tgt zeroSeq = zeroObj
  splitLeft : Obj → CofSeq
  splitLeft_src : ∀ X, src (splitLeft X) = X
  splitLeft_mid : ∀ X, mid (splitLeft X) = X
  splitLeft_tgt : ∀ X, tgt (splitLeft X) = zeroObj
  splitRight : Obj → CofSeq
  splitRight_src : ∀ X, src (splitRight X) = zeroObj
  splitRight_mid : ∀ X, mid (splitRight X) = X
  splitRight_tgt : ∀ X, tgt (splitRight X) = X

/-- An exact functor between Waldhausen categories. -/
structure ExactFunctor (C D : WaldCat) where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ {X Y}, C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : ∀ X, mapHom (C.id X) = D.id (mapObj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    mapHom (C.comp g f) = D.comp (mapHom g) (mapHom f)
  map_zeroObj : mapObj C.zeroObj = D.zeroObj
  map_zeroHom : ∀ X Y, mapHom (C.zeroHom X Y) = D.zeroHom (mapObj X) (mapObj Y)
  map_weq : ∀ {X Y} {f : C.Hom X Y}, C.IsWeq f → D.IsWeq (mapHom f)
  mapCof : C.CofSeq → D.CofSeq
  mapCof_src : ∀ s, D.src (mapCof s) = mapObj (C.src s)
  mapCof_mid : ∀ s, D.mid (mapCof s) = mapObj (C.mid s)
  mapCof_tgt : ∀ s, D.tgt (mapCof s) = mapObj (C.tgt s)

/-- Identity exact functor. -/
def ExactFunctor.id (C : WaldCat) : ExactFunctor C C where
  mapObj X := X
  mapHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zeroObj := rfl
  map_zeroHom _ _ := rfl
  map_weq h := h
  mapCof s := s
  mapCof_src _ := rfl
  mapCof_mid _ := rfl
  mapCof_tgt _ := rfl

/-- Composition of exact functors. -/
def ExactFunctor.comp {C D E : WaldCat} (G : ExactFunctor D E) (F : ExactFunctor C D) :
    ExactFunctor C E where
  mapObj X := G.mapObj (F.mapObj X)
  mapHom f := G.mapHom (F.mapHom f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
  map_zeroObj := by rw [F.map_zeroObj, G.map_zeroObj]
  map_zeroHom X Y := by rw [F.map_zeroHom, G.map_zeroHom]
  map_weq h := G.map_weq (F.map_weq h)
  mapCof s := G.mapCof (F.mapCof s)
  mapCof_src s := by rw [G.mapCof_src, F.mapCof_src]
  mapCof_mid s := by rw [G.mapCof_mid, F.mapCof_mid]
  mapCof_tgt s := by rw [G.mapCof_tgt, F.mapCof_tgt]

/-- A natural weak equivalence between exact functors. -/
structure ExactNatWeq {C D : WaldCat} (F G : ExactFunctor C D) where
  app : ∀ X, D.Hom (F.mapObj X) (G.mapObj X)
  isWeq : ∀ X, D.IsWeq (app X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (G.mapHom f) (app X) = D.comp (app Y) (F.mapHom f)

/-- A cofibration sequence `F' ↪ F ↠ F''` of exact functors `C → D`. -/
structure ExactSeqOfFunctors {C D : WaldCat} (F' F F'' : ExactFunctor C D) where
  seq : C.Obj → D.CofSeq
  seq_src : ∀ X, D.src (seq X) = F'.mapObj X
  seq_mid : ∀ X, D.mid (seq X) = F.mapObj X
  seq_tgt : ∀ X, D.tgt (seq X) = F''.mapObj X

/-- Cofibration sequences in the unit Waldhausen category `PointWald`. -/
inductive PointCof : Type
  | zero
  | splitL
  | splitR

/-- Hom types in `PointWald`: `End(1) = {zero, id}` (`Bool`), all other homs are `{0}`. -/
def pointHom : Bool → Bool → Type
  | true, true => Bool
  | _, _ => PUnit

/-- The unit (point) Waldhausen category generated by one non-zero object `true`
    and the zero object `false`. -/
def PointWald : WaldCat where
  Obj := Bool
  Hom := pointHom
  id := fun | false => PUnit.unit | true => true
  comp {a b c} g f := match a, b, c, g, f with
    | true, true, true, x, y => and x y
    | true, false, true, _, _ => false
    | false, _, false, _, _ => PUnit.unit
    | false, _, true, _, _ => PUnit.unit
    | true, _, false, _, _ => PUnit.unit
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases h <;> rfl
    · rfl
    · cases f <;> rfl
    · rfl
    · cases h <;> cases g <;> cases f <;> rfl
  id_comp {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · cases f <;> rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · cases f <;> rfl
  zeroObj := false
  zeroHom a b := match a, b with
    | true, true => false
    | false, false => PUnit.unit
    | false, true => PUnit.unit
    | true, false => PUnit.unit
  zero_id := rfl
  comp_zero {a b c} f := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases f <;> rfl
  zero_comp {a b c} f := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases f <;> rfl
  IsWeq {a b} f := match a, b, f with
    | false, false, _ => True
    | true, true, true => True
    | _, _, _ => False
  weq_id := fun | false => trivial | true => trivial
  weq_comp {a b c g f} hg hf := by
    cases a <;> cases b <;> cases c
    · trivial
    · exact hg
    · trivial
    · exact hf
    · exact hf
    · exact hg
    · exact hg
    · cases g <;> cases f <;> trivial
  CofSeq := PointCof
  src := fun | .zero => false | .splitL => true | .splitR => false
  mid := fun | .zero => false | .splitL => true | .splitR => true
  tgt := fun | .zero => false | .splitL => false | .splitR => true
  incl := fun | .zero => PUnit.unit | .splitL => true | .splitR => PUnit.unit
  proj := fun | .zero => PUnit.unit | .splitL => PUnit.unit | .splitR => true
  proj_incl := fun | .zero => rfl | .splitL => rfl | .splitR => rfl
  zeroSeq := .zero
  zeroSeq_src := rfl
  zeroSeq_mid := rfl
  zeroSeq_tgt := rfl
  splitLeft := fun | false => .zero | true => .splitL
  splitLeft_src := fun | false => rfl | true => rfl
  splitLeft_mid := fun | false => rfl | true => rfl
  splitLeft_tgt := fun | false => rfl | true => rfl
  splitRight := fun | false => .zero | true => .splitR
  splitRight_src := fun | false => rfl | true => rfl
  splitRight_mid := fun | false => rfl | true => rfl
  splitRight_tgt := fun | false => rfl | true => rfl

/-- The canonical evaluation exact functor `PointWald → C` sending `true ↦ X`. -/
def evalObj (C : WaldCat) (X : C.Obj) : ExactFunctor PointWald C where
  mapObj := fun | false => C.zeroObj | true => X
  mapHom {a b} f := match a, b, f with
    | false, false, _ => C.zeroHom C.zeroObj C.zeroObj
    | false, true, _ => C.zeroHom C.zeroObj X
    | true, false, _ => C.zeroHom X C.zeroObj
    | true, true, false => C.zeroHom X X
    | true, true, true => C.id X
  map_id := fun
    | false => C.zero_id.symm
    | true => rfl
  map_comp {a b c} g f := by
    cases a <;> cases b <;> cases c
    · exact (C.zero_comp _).symm
    · exact (C.comp_zero _).symm
    · exact (C.zero_comp _).symm
    · cases g
      · exact (C.zero_comp _).symm
      · exact (C.id_comp _).symm
    · exact (C.zero_comp _).symm
    · exact (C.comp_zero _).symm
    · cases f
      · exact (C.comp_zero _).symm
      · exact (C.comp_id _).symm
    · cases g <;> cases f
      · exact (C.zero_comp _).symm
      · exact (C.zero_comp _).symm
      · exact (C.comp_zero _).symm
      · exact (C.id_comp _).symm
  map_zeroObj := rfl
  map_zeroHom a b := by
    cases a <;> cases b <;> rfl
  map_weq {a b f} h := by
    cases a <;> cases b
    · rw [← C.zero_id]; exact C.weq_id C.zeroObj
    · exact False.elim h
    · exact False.elim h
    · cases f
      · exact False.elim h
      · exact C.weq_id X
  mapCof := fun | .zero => C.zeroSeq | .splitL => C.splitLeft X | .splitR => C.splitRight X
  mapCof_src := fun | .zero => C.zeroSeq_src | .splitL => C.splitLeft_src X | .splitR => C.splitRight_src X
  mapCof_mid := fun | .zero => C.zeroSeq_mid | .splitL => C.splitLeft_mid X | .splitR => C.splitRight_mid X
  mapCof_tgt := fun | .zero => C.zeroSeq_tgt | .splitL => C.splitLeft_tgt X | .splitR => C.splitRight_tgt X

/-- A functor `WaldCat → AbGroup` invariant under natural weak equivalences (without yet
    requiring Waldhausen additivity). -/
structure PreAdditiveInvariant where
  val : WaldCat → AbGroup
  map : ∀ {C D : WaldCat}, ExactFunctor C D → AbHom (val C) (val D)
  map_id : ∀ (C : WaldCat) (x : (val C).Carrier), (map (ExactFunctor.id C)).toFun x = x
  map_comp : ∀ {C D E : WaldCat} (G : ExactFunctor D E) (F : ExactFunctor C D) (x : (val C).Carrier),
    (map (G.comp F)).toFun x = (map G).toFun ((map F).toFun x)
  map_weq : ∀ {C D : WaldCat} {F G : ExactFunctor C D},
    ExactNatWeq F G → ∀ x, (map F).toFun x = (map G).toFun x

/-- An abelian-group-valued additive invariant on Waldhausen categories: functorial,
    weak-equivalence invariant, and satisfying Waldhausen additivity. -/
structure AdditiveInvariant extends PreAdditiveInvariant where
  waldhausen_additivity :
    ∀ {C D : WaldCat} {F' F F'' : ExactFunctor C D},
      ExactSeqOfFunctors F' F F'' →
      ∀ x, (map F).toFun x = (val D).add ((map F').toFun x) ((map F'').toFun x)

/-- Natural transformation between additive invariants. -/
structure AddInvNatTrans (E₁ E₂ : AdditiveInvariant) where
  comp : ∀ C : WaldCat, AbHom (E₁.val C) (E₂.val C)
  naturality : ∀ {C D : WaldCat} (F : ExactFunctor C D) (x : (E₁.val C).Carrier),
    (comp D).toFun ((E₁.map F).toFun x) = (E₂.map F).toFun ((comp C).toFun x)

/-- Blumberg–Gepner–Tabuada universal property at `π₀`: `(U, u₀)` is initial among
    pointed additive invariants `(E, u ∈ E(PointWald))`. -/
def IsUniversalAdditiveInvariant (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier) : Prop :=
  ∀ (E : AdditiveInvariant) (u : (E.val PointWald).Carrier),
    (∃ η : AddInvNatTrans U E, (η.comp PointWald).toFun u₀ = u) ∧
    (∀ η₁ η₂ : AddInvNatTrans U E,
      (η₁.comp PointWald).toFun u₀ = u →
      (η₂.comp PointWald).toFun u₀ = u →
      ∀ (C : WaldCat) (x : (U.val C).Carrier),
        (η₁.comp C).toFun x = (η₂.comp C).toFun x)

/-- The usual Grothendieck group `K_0(C)` of a Waldhausen category `C`. -/
structure IsUsualK0 (C : WaldCat) (G : AbGroup) where
  cls : C.Obj → G.Carrier
  cls_zero : cls C.zeroObj = G.zero
  cls_weq : ∀ {X Y} (f : C.Hom X Y), C.IsWeq f → cls X = cls Y
  cls_cof : ∀ s : C.CofSeq, cls (C.mid s) = G.add (cls (C.src s)) (cls (C.tgt s))
  univ_exists : ∀ (H : AbGroup) (φ : C.Obj → H.Carrier),
    φ C.zeroObj = H.zero →
    (∀ {X Y} (f : C.Hom X Y), C.IsWeq f → φ X = φ Y) →
    (∀ s : C.CofSeq, φ (C.mid s) = H.add (φ (C.src s)) (φ (C.tgt s))) →
    ∃ ψ : AbHom G H, ∀ X, ψ.toFun (cls X) = φ X
  univ_unique : ∀ (H : AbGroup) (ψ₁ ψ₂ : AbHom G H),
    (∀ X, ψ₁.toFun (cls X) = ψ₂.toFun (cls X)) →
    ∀ x, ψ₁.toFun x = ψ₂.toFun x

/-! ## General Linear Groups, Elementary Matrices, and `K_1(R)` -/

/-- `n × n` matrices over `R`. -/
def Mat (R : Ring) (n : Nat) : Type := Fin n → Fin n → R.Carrier

/-- Identity `n × n` matrix. -/
def matId (R : Ring) (n : Nat) : Mat R n :=
  fun i j => if i = j then R.one else R.zero

/-- Matrix multiplication. -/
def matMul {R : Ring} {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i k => finSum R.zero R.add (fun j => R.mul (A i j) (B j k))

/-- Invertible `n × n` matrices `GL_n(R)`. -/
structure GLMatrix (R : Ring) (n : Nat) where
  val : Mat R n
  inv : Mat R n
  mul_inv : matMul val inv = matId R n
  inv_mul : matMul inv val = matId R n

/-- Multiplication predicate for `GL_n(R)` (avoiding heavy proof terms in statements). -/
def IsGLMul {R : Ring} {n : Nat} (A B C : GLMatrix R n) : Prop :=
  C.val = matMul A.val B.val

/-- Stabilization predicate: `B = diag(A, 1)` in `GL_{n+1}(R)`. -/
def IsGLStab {R : Ring} {n : Nat} (A : GLMatrix R n) (B : GLMatrix R (n + 1)) : Prop :=
  ∀ i j : Fin (n + 1),
    B.val i j =
      if hi : i.1 < n then
        if hj : j.1 < n then A.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else R.zero
      else
        if j.1 < n then R.zero else R.one

/-- Elementary matrix predicate: `E = I_n + r · E_{p,q}` with `p ≠ q`. -/
def IsElemMat {R : Ring} {n : Nat} (p q : Fin n) (_ : p ≠ q) (r : R.Carrier)
    (E : GLMatrix R n) : Prop :=
  ∀ i j : Fin n,
    E.val i j =
      if i = p ∧ j = q then r
      else if i = j then R.one
      else R.zero

/-- Block upper-triangular matrix predicate: `M = [[A, B], [0, C]]` in `GL_{m+k}(R)`,
    representing an exact sequence `(R^m, A) ↪ (R^{m+k}, M) ↠ (R^k, C)` of automorphisms. -/
def IsBlockUpper {R : Ring} {m k : Nat}
    (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier) (C : GLMatrix R k)
    (M : GLMatrix R (m + k)) : Prop :=
  ∀ i j : Fin (m + k),
    M.val i j =
      if hi : i.1 < m then
        if hj : j.1 < m then A.val ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B ⟨i.1, hi⟩ ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
      else
        if hj : j.1 < m then R.zero
        else C.val ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
                   ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

/-- Whitehead's classical `K_1(R) = colim GL_n(R) / E_n(R)`. -/
structure IsUsualK1 (R : Ring) (G : AbGroup) (cls : ∀ {n}, GLMatrix R n → G.Carrier) : Prop where
  cls_eq : ∀ {n} (A B : GLMatrix R n), A.val = B.val → cls A = cls B
  cls_mul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → cls C = G.add (cls A) (cls B)
  cls_stab : ∀ {n} (A : GLMatrix R n) (B : GLMatrix R (n + 1)), IsGLStab A B → cls B = cls A
  cls_elem : ∀ {n} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) (E : GLMatrix R n),
    IsElemMat p q hne r E → cls E = G.zero
  univ_exists : ∀ (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier),
    (∀ {n} (A B : GLMatrix R n), A.val = B.val → φ A = φ B) →
    (∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B)) →
    (∀ {n} (A : GLMatrix R n) (B : GLMatrix R (n + 1)), IsGLStab A B → φ B = φ A) →
    (∀ {n} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) (E : GLMatrix R n),
      IsElemMat p q hne r E → φ E = H.zero) →
    ∃ ψ : AbHom G H, ∀ {n} (A : GLMatrix R n), ψ.toFun (cls A) = φ A
  univ_unique : ∀ (H : AbGroup) (ψ₁ ψ₂ : AbHom G H),
    (∀ {n} (A : GLMatrix R n), ψ₁.toFun (cls A) = ψ₂.toFun (cls A)) →
    ∀ x, ψ₁.toFun x = ψ₂.toFun x

/-- Bass / Waldhausen-additivity characterization of `K_1(R)` on automorphisms of finitely
    generated free `R`-modules: composition additivity + block upper-triangular additivity. -/
structure IsAdditiveK1 (R : Ring) (G : AbGroup) (cls : ∀ {n}, GLMatrix R n → G.Carrier) : Prop where
  cls_eq : ∀ {n} (A B : GLMatrix R n), A.val = B.val → cls A = cls B
  cls_mul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → cls C = G.add (cls A) (cls B)
  cls_block_upper : ∀ {m k} (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier)
    (C : GLMatrix R k) (M : GLMatrix R (m + k)),
    IsBlockUpper A B C M → cls M = G.add (cls A) (cls C)
  univ_exists : ∀ (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier),
    (∀ {n} (A B : GLMatrix R n), A.val = B.val → φ A = φ B) →
    (∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B)) →
    (∀ {m k} (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier)
      (C : GLMatrix R k) (M : GLMatrix R (m + k)),
      IsBlockUpper A B C M → φ M = H.add (φ A) (φ C)) →
    ∃ ψ : AbHom G H, ∀ {n} (A : GLMatrix R n), ψ.toFun (cls A) = φ A
  univ_unique : ∀ (H : AbGroup) (ψ₁ ψ₂ : AbHom G H),
    (∀ {n} (A : GLMatrix R n), ψ₁.toFun (cls A) = ψ₂.toFun (cls A)) →
    ∀ x, ψ₁.toFun x = ψ₂.toFun x

/-! ## Concrete Ring `ℤ/3ℤ` for Non-Trivial `K_1` Witness -/

/-- Elements of `𝔽₃ = ℤ/3ℤ`. -/
inductive F3 : Type
  | z0 | z1 | z2

/-- Addition in `𝔽₃`. -/
def f3Add : F3 → F3 → F3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

/-- Negation in `𝔽₃`. -/
def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

/-- Multiplication in `𝔽₃`. -/
def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .z2, .z2 => .z1

/-- The field `𝔽₃ = ℤ/3ℤ` as a `Ring`. -/
def F3Ring : Ring where
  Carrier := F3
  zero := .z0
  one := .z1
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The `1 × 1` matrix `[-1] = [2] ∈ GL₁(𝔽₃)`. -/
def negOneMat1 : GLMatrix F3Ring 1 where
  val _ _ := .z2
  inv _ _ := .z2
  mul_inv := by
    funext i j
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    subst hi; subst hj; rfl
  inv_mul := by
    funext i j
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    subst hi; subst hj; rfl

/-! ## Main Theorem -/

/--
Main theorem for MO 302658 (*Using the universal property of K-theory*):

1. **Universal Additive Invariant & Recovery of Usual `K_0`**:
   A universal additive invariant `(U, u₀)` exists, every Waldhausen category `C` admits a
   usual Grothendieck group `K_0(C)`, and **any** universal additive invariant `(U, u₀)` is
   canonically isomorphic on `C` to **any** usual Grothendieck group `G` of `C`, mapping
   `U(evalObj C X)(u₀) ↦ [X]` for every object `X`.
2. **Recovery of `K_1(R)` from Waldhausen Additivity on Automorphisms**:
   For every ring `R`, Whitehead's `K_1(R) = colim GL_n(R)/E_n(R)` and Bass's
   Waldhausen-additive `K_1(R)` both exist and are canonically isomorphic via an isomorphism
   preserving every invertible matrix class.
3. **Non-Degenerate Positive Witnesses**:
   `U(PointWald) ≅ ℤ` sending `u₀ ↦ 1` for every universal additive invariant `(U, u₀)`, and
   `K_1(𝔽₃)` is nontrivial (`[-1] ≠ 0`).
4. **Non-Degenerate Negative Witness (Necessity of Waldhausen Additivity)**:
   There exists a functorial, weak-equivalence-invariant `PreAdditiveInvariant` that violates
   Waldhausen additivity on an explicit exact sequence of exact functors.
-/
theorem main :
    -- Clause 1: Universal additive invariant exists and reproduces usual K_0 on every WaldCat
    ((∃ (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier),
        IsUniversalAdditiveInvariant U u₀) ∧
     (∀ C : WaldCat, ∃ G : AbGroup, Nonempty (IsUsualK0 C G)) ∧
     (∀ (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier),
        IsUniversalAdditiveInvariant U u₀ →
        ∀ (C : WaldCat) (G : AbGroup) (hG : IsUsualK0 C G),
          ∃ iso : AbIso (U.val C) G,
            ∀ X : C.Obj, iso.fwd.toFun ((U.map (evalObj C X)).toFun u₀) = hG.cls X)) ∧
    -- Clause 2: Waldhausen additivity on Aut(Free_f(R)) reproduces Whitehead's K_1(R)
    (∀ R : Ring,
      (∃ (G : AbGroup) (cls : ∀ {n}, GLMatrix R n → G.Carrier),
        IsUsualK1 R G cls ∧ IsAdditiveK1 R G cls) ∧
      (∀ (G₁ G₂ : AbGroup)
         (cls₁ : ∀ {n}, GLMatrix R n → G₁.Carrier)
         (cls₂ : ∀ {n}, GLMatrix R n → G₂.Carrier),
        IsUsualK1 R G₁ cls₁ → IsAdditiveK1 R G₂ cls₂ →
        ∃ iso : AbIso G₁ G₂, ∀ {n} (A : GLMatrix R n), iso.fwd.toFun (cls₁ A) = cls₂ A)) ∧
    -- Clause 3: Non-degenerate positive witnesses (K_0(PointWald) ≅ ℤ and K_1(𝔽₃) ≠ 0)
    ((∀ (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier),
        IsUniversalAdditiveInvariant U u₀ →
        ∃ iso : AbIso (U.val PointWald) IntAbGroup, iso.fwd.toFun u₀ = (1 : Int)) ∧
     (∀ (G : AbGroup) (cls : ∀ {n}, GLMatrix F3Ring n → G.Carrier),
        IsUsualK1 F3Ring G cls → cls negOneMat1 ≠ G.zero)) ∧
    -- Clause 4: Negative witness — functorial + weq-invariant does NOT imply additivity
    (∃ (E : PreAdditiveInvariant) (C : WaldCat)
       (F' F F'' : ExactFunctor PointWald C),
       Nonempty (ExactSeqOfFunctors F' F F'') ∧
       ∃ u : (E.val PointWald).Carrier,
         (E.map F).toFun u ≠ (E.val C).add ((E.map F').toFun u) ((E.map F'').toFun u)) := by
  sorry

end OMA.S_mo_302658
