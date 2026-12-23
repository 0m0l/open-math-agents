import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_251597

/-!
# Models of a Pointed Protomodular (Homological) Variety in Lex Categories and `Top` (MO-251597)

By Bourn–Janelidze, an algebraic variety is homological (pointed protomodular) if and only if
its theory has a unique constant `0`, `n ≥ 1` binary operations `α_1, ..., α_n` with
`α_i(x, x) = 0`, and an `(n + 1)`-ary operation `θ` with `θ(α_1(x, y), ..., α_n(x, y), y) = x`.

We formalize:
1. For any finitely complete (lex) category `L` and any pointed protomodular signature `T`,
   the category `Mod_T(L)` of internal `T`-algebras in `L` is pointed, finitely complete,
   and Bourn protomodular (satisfies the Split Short Five Lemma).
2. General regularity criterion: if a lex category `L` carries a pullback-stable class `E` of
   morphisms such that `E`-homomorphisms are regular epimorphisms in `Mod_T(L)` and every
   morphism in `Mod_T(L)` admits an `E`-epi / mono factorization (in particular whenever `L` is
   regular and creates regular epis), then `Mod_T(L)` is regular and hence homological.
3. What is special about `Top` (Borceux–Clementino): although `Top` is not regular, every
   surjective quotient `T`-homomorphism from a topological `T`-algebra is automatically an open
   map; open surjections are closed under finite products and pullbacks in `Top`, so `Mod_T(Top)`
   is regular (every morphism factors through its open quotient algebra) and hence homological.
4. Non-degenerate witnesses:
   - `Top` itself is not regular (explicit 4-point/3-point/2-point pullback failure of a quotient map);
   - Protomodularity is essential for openness (explicit 4-element topological monoid with a
     non-open quotient homomorphism);
   - Inhabited non-trivial `n = 1` and `n = 2` topological pointed protomodular algebras.
-/

/-! ## 1. Categories and Finite Limits (Lex Categories) -/

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure Cat.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Predicate that a morphism is an isomorphism. -/
def IsIso.{u, v} (C : Cat.{u, v}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- Predicate that a morphism is a monomorphism. -/
def IsMono.{u, v} (C : Cat.{u, v}) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Z X), C.comp u m = C.comp v m → u = v

/-- Predicate that a morphism is a regular epimorphism (coequalizer of some parallel pair). -/
def IsRegularEpi.{u, v} (C : Cat.{u, v}) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∃ (R : C.Obj) (p1 p2 : C.Hom R X),
    C.comp p1 e = C.comp p2 e ∧
    ∀ {Z : C.Obj} (h : C.Hom X Z), C.comp p1 h = C.comp p2 h →
      ∃ u : C.Hom Y Z, C.comp e u = h ∧ ∀ u' : C.Hom Y Z, C.comp e u' = h → u' = u

/-- A terminal object in `C`. -/
structure TerminalObj.{u, v} (C : Cat.{u, v}) where
  obj : C.Obj
  toTerm : ∀ X, C.Hom X obj
  uniq : ∀ {X} (f : C.Hom X obj), f = toTerm X

/-- A chosen binary product of `X` and `Y` in `C`. -/
structure BinaryProd.{u, v} (C : Cat.{u, v}) (X Y : C.Obj) where
  obj : C.Obj
  fst : C.Hom obj X
  snd : C.Hom obj Y
  lift : ∀ {Z}, C.Hom Z X → C.Hom Z Y → C.Hom Z obj
  lift_fst : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp (lift f g) fst = f
  lift_snd : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp (lift f g) snd = g
  lift_uniq : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y) (h : C.Hom Z obj),
    C.comp h fst = f → C.comp h snd = g → h = lift f g

/-- A chosen pullback of `f : X → Z` and `g : Y → Z` in `C`. -/
structure PullbackCone.{u, v} (C : Cat.{u, v}) {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) where
  obj : C.Obj
  fst : C.Hom obj X
  snd : C.Hom obj Y
  comm : C.comp fst f = C.comp snd g
  lift : ∀ {W} (u : C.Hom W X) (v : C.Hom W Y), C.comp u f = C.comp v g → C.Hom W obj
  lift_fst : ∀ {W} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp u f = C.comp v g),
    C.comp (lift u v h) fst = u
  lift_snd : ∀ {W} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp u f = C.comp v g),
    C.comp (lift u v h) snd = v
  lift_uniq : ∀ {W} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp u f = C.comp v g)
    (k : C.Hom W obj), C.comp k fst = u → C.comp k snd = v → k = lift u v h

/-- A finitely complete (lex) category with chosen terminal object, binary products, and pullbacks. -/
structure LexCat.{u, v} where
  cat : Cat.{u, v}
  term : TerminalObj cat
  prod : ∀ X Y : cat.Obj, BinaryProd cat X Y
  pullback : ∀ {X Y Z : cat.Obj} (f : cat.Hom X Z) (g : cat.Hom Y Z), PullbackCone cat f g

/-- Product morphism `f × g` in a lex category. -/
def prodMap.{u, v} (L : LexCat.{u, v}) {X Y X' Y' : L.cat.Obj}
    (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.Hom (L.prod X Y).obj (L.prod X' Y').obj :=
  (L.prod X' Y').lift (L.cat.comp (L.prod X Y).fst f) (L.cat.comp (L.prod X Y).snd g)

/-- Finite `k`-fold power `X^k` in a lex category, built inductively from `term` and `prod`. -/
def powObj.{u, v} (L : LexCat.{u, v}) (X : L.cat.Obj) : Nat → L.cat.Obj
  | 0 => L.term.obj
  | k + 1 => (L.prod X (powObj L X k)).obj

/-- `i`-th projection `X^k → X` for `i : Fin k`. -/
def powProj.{u, v} (L : LexCat.{u, v}) (X : L.cat.Obj) :
    ∀ {k : Nat}, Fin k → L.cat.Hom (powObj L X k) X
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, _⟩ => (L.prod X (powObj L X k)).fst
  | k + 1, ⟨j + 1, hj⟩ =>
      L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- Tuple morphism `W → X^k` from a `Fin k`-indexed family of morphisms `W → X`. -/
def powLift.{u, v} (L : LexCat.{u, v}) {W X : L.cat.Obj} :
    ∀ {k : Nat}, (Fin k → L.cat.Hom W X) → L.cat.Hom W (powObj L X k)
  | 0, _ => L.term.toTerm W
  | k + 1, fs =>
      (L.prod X (powObj L X k)).lift (fs ⟨0, Nat.zero_lt_succ k⟩)
        (powLift L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

/-- Functorial `k`-th power `f^k : X^k → Y^k` of a morphism `f : X → Y`. -/
def powMap.{u, v} (L : LexCat.{u, v}) {X Y : L.cat.Obj} (f : L.cat.Hom X Y) :
    ∀ k : Nat, L.cat.Hom (powObj L X k) (powObj L Y k)
  | 0 => L.term.toTerm L.term.obj
  | k + 1 => prodMap L f (powMap L f k)

/-! ## 2. Pointed Protomodular (Bourn–Janelidze) Signatures and Internal Models -/

/--
A pointed Bourn–Janelidze protomodular signature:
- `n ≥ 1` binary operations `α_0, ..., α_{n-1}` satisfying `α_i(x, x) = 0`,
- an `(n + 1)`-ary operation `θ` satisfying `θ(α_0(x, y), ..., α_{n-1}(x, y), y) = x`,
- an arbitrary family of extra finitary pointed operations `Op` of arities `arity`.
-/
structure PointedProtoSig where
  n : Nat
  hn : n ≥ 1
  Op : Type
  arity : Op → Nat

/-- An internal model (algebra) of a pointed protomodular signature `T` in a lex category `L`. -/
structure ProtoAlg.{u, v} (L : LexCat.{u, v}) (T : PointedProtoSig) where
  carrier : L.cat.Obj
  zero : L.cat.Hom L.term.obj carrier
  alpha : Fin T.n → L.cat.Hom (L.prod carrier carrier).obj carrier
  theta : L.cat.Hom (L.prod (powObj L carrier T.n) carrier).obj carrier
  extra : ∀ op : T.Op, L.cat.Hom (powObj L carrier (T.arity op)) carrier
  alpha_diag : ∀ i : Fin T.n,
    L.cat.comp ((L.prod carrier carrier).lift (L.cat.id carrier) (L.cat.id carrier)) (alpha i) =
    L.cat.comp (L.term.toTerm carrier) zero
  theta_alpha :
    L.cat.comp
      ((L.prod (powObj L carrier T.n) carrier).lift
        (powLift L (fun i : Fin T.n => alpha i))
        (L.prod carrier carrier).snd)
      theta =
    (L.prod carrier carrier).fst
  extra_zero : ∀ op : T.Op,
    L.cat.comp (powLift L (fun _ : Fin (T.arity op) => zero)) (extra op) = zero

/-- A homomorphism of internal `T`-algebras in a lex category `L`. -/
structure ProtoHom.{u, v} (L : LexCat.{u, v}) (T : PointedProtoSig) (A B : ProtoAlg L T) where
  hom : L.cat.Hom A.carrier B.carrier
  pres_zero : L.cat.comp A.zero hom = B.zero
  pres_alpha : ∀ i : Fin T.n,
    L.cat.comp (A.alpha i) hom = L.cat.comp (prodMap L hom hom) (B.alpha i)
  pres_theta :
    L.cat.comp A.theta hom =
    L.cat.comp (prodMap L (powMap L hom T.n) hom) B.theta
  pres_extra : ∀ op : T.Op,
    L.cat.comp (A.extra op) hom = L.cat.comp (powMap L hom (T.arity op)) (B.extra op)

/-- Identity homomorphism of internal `T`-algebras. -/
def protoHomId.{u, v} (L : LexCat.{u, v}) (T : PointedProtoSig) (A : ProtoAlg L T) :
    ProtoHom L T A A where
  hom := L.cat.id A.carrier
  pres_zero := L.cat.comp_id A.zero
  pres_alpha := fun i => by
    rw [L.cat.comp_id]
    have hprod : L.cat.id (L.prod A.carrier A.carrier).obj =
        prodMap L (L.cat.id A.carrier) (L.cat.id A.carrier) := by
      unfold prodMap
      apply (L.prod A.carrier A.carrier).lift_uniq
      · rw [L.cat.id_comp, L.cat.comp_id]
      · rw [L.cat.id_comp, L.cat.comp_id]
    rw [← hprod, L.cat.id_comp]
  pres_theta := by
    rw [L.cat.comp_id]
    have hpow : ∀ k : Nat, powMap L (L.cat.id A.carrier) k = L.cat.id (powObj L A.carrier k) := by
      intro k
      induction k with
      | zero => exact (L.term.uniq (L.cat.id L.term.obj)).symm
      | succ k ih =>
          dsimp only [powMap, powObj]
          rw [ih]
          symm
          unfold prodMap
          apply (L.prod A.carrier (powObj L A.carrier k)).lift_uniq
          · rw [L.cat.id_comp, L.cat.comp_id]
          · rw [L.cat.id_comp, L.cat.comp_id]
    rw [hpow T.n]
    have hprod : L.cat.id (L.prod (powObj L A.carrier T.n) A.carrier).obj =
        prodMap L (L.cat.id (powObj L A.carrier T.n)) (L.cat.id A.carrier) := by
      unfold prodMap
      apply (L.prod (powObj L A.carrier T.n) A.carrier).lift_uniq
      · rw [L.cat.id_comp, L.cat.comp_id]
      · rw [L.cat.id_comp, L.cat.comp_id]
    rw [← hprod, L.cat.id_comp]
  pres_extra := fun op => by
    rw [L.cat.comp_id]
    have hpow : ∀ k : Nat, powMap L (L.cat.id A.carrier) k = L.cat.id (powObj L A.carrier k) := by
      intro k
      induction k with
      | zero => exact (L.term.uniq (L.cat.id L.term.obj)).symm
      | succ k ih =>
          dsimp only [powMap, powObj]
          rw [ih]
          symm
          unfold prodMap
          apply (L.prod A.carrier (powObj L A.carrier k)).lift_uniq
          · rw [L.cat.id_comp, L.cat.comp_id]
          · rw [L.cat.id_comp, L.cat.comp_id]
    rw [hpow (T.arity op), L.cat.id_comp]

/-- Composition of homomorphisms of internal `T`-algebras. -/
def protoHomComp.{u, v} (L : LexCat.{u, v}) (T : PointedProtoSig) {A B C : ProtoAlg L T}
    (f : ProtoHom L T A B) (g : ProtoHom L T B C) : ProtoHom L T A C where
  hom := L.cat.comp f.hom g.hom
  pres_zero := by
    rw [← L.cat.comp_assoc, f.pres_zero, g.pres_zero]
  pres_alpha := fun i => by
    rw [← L.cat.comp_assoc, f.pres_alpha i, L.cat.comp_assoc, g.pres_alpha i, ← L.cat.comp_assoc]
    have hpm : L.cat.comp (prodMap L f.hom f.hom) (prodMap L g.hom g.hom) =
        prodMap L (L.cat.comp f.hom g.hom) (L.cat.comp f.hom g.hom) := by
      unfold prodMap
      apply (L.prod C.carrier C.carrier).lift_uniq
      · rw [L.cat.comp_assoc, (L.prod C.carrier C.carrier).lift_fst,
            ← L.cat.comp_assoc, (L.prod B.carrier B.carrier).lift_fst, L.cat.comp_assoc]
      · rw [L.cat.comp_assoc, (L.prod C.carrier C.carrier).lift_snd,
            ← L.cat.comp_assoc, (L.prod B.carrier B.carrier).lift_snd, L.cat.comp_assoc]
    rw [hpm]
  pres_theta := by
    rw [← L.cat.comp_assoc, f.pres_theta, L.cat.comp_assoc, g.pres_theta, ← L.cat.comp_assoc]
    have hpow : ∀ k : Nat,
        L.cat.comp (powMap L f.hom k) (powMap L g.hom k) =
        powMap L (L.cat.comp f.hom g.hom) k := by
      intro k
      induction k with
      | zero => exact L.term.uniq _
      | succ k ih =>
          change L.cat.comp (prodMap L f.hom (powMap L f.hom k))
              (prodMap L g.hom (powMap L g.hom k)) =
            prodMap L (L.cat.comp f.hom g.hom) (powMap L (L.cat.comp f.hom g.hom) k)
          unfold prodMap
          apply (L.prod C.carrier (powObj L C.carrier k)).lift_uniq
          · rw [L.cat.comp_assoc, (L.prod C.carrier (powObj L C.carrier k)).lift_fst,
                ← L.cat.comp_assoc, (L.prod B.carrier (powObj L B.carrier k)).lift_fst,
                L.cat.comp_assoc]
          · rw [L.cat.comp_assoc, (L.prod C.carrier (powObj L C.carrier k)).lift_snd,
                ← L.cat.comp_assoc, (L.prod B.carrier (powObj L B.carrier k)).lift_snd,
                L.cat.comp_assoc, ih]
    have hpm : L.cat.comp (prodMap L (powMap L f.hom T.n) f.hom)
          (prodMap L (powMap L g.hom T.n) g.hom) =
        prodMap L (powMap L (L.cat.comp f.hom g.hom) T.n) (L.cat.comp f.hom g.hom) := by
      unfold prodMap
      apply (L.prod (powObj L C.carrier T.n) C.carrier).lift_uniq
      · rw [L.cat.comp_assoc, (L.prod (powObj L C.carrier T.n) C.carrier).lift_fst,
            ← L.cat.comp_assoc, (L.prod (powObj L B.carrier T.n) B.carrier).lift_fst,
            L.cat.comp_assoc, hpow T.n]
      · rw [L.cat.comp_assoc, (L.prod (powObj L C.carrier T.n) C.carrier).lift_snd,
            ← L.cat.comp_assoc, (L.prod (powObj L B.carrier T.n) B.carrier).lift_snd,
            L.cat.comp_assoc]
    rw [hpm]
  pres_extra := fun op => by
    rw [← L.cat.comp_assoc, f.pres_extra op, L.cat.comp_assoc, g.pres_extra op, ← L.cat.comp_assoc]
    have hpow : ∀ k : Nat,
        L.cat.comp (powMap L f.hom k) (powMap L g.hom k) =
        powMap L (L.cat.comp f.hom g.hom) k := by
      intro k
      induction k with
      | zero => exact L.term.uniq _
      | succ k ih =>
          change L.cat.comp (prodMap L f.hom (powMap L f.hom k))
              (prodMap L g.hom (powMap L g.hom k)) =
            prodMap L (L.cat.comp f.hom g.hom) (powMap L (L.cat.comp f.hom g.hom) k)
          unfold prodMap
          apply (L.prod C.carrier (powObj L C.carrier k)).lift_uniq
          · rw [L.cat.comp_assoc, (L.prod C.carrier (powObj L C.carrier k)).lift_fst,
                ← L.cat.comp_assoc, (L.prod B.carrier (powObj L B.carrier k)).lift_fst,
                L.cat.comp_assoc]
          · rw [L.cat.comp_assoc, (L.prod C.carrier (powObj L C.carrier k)).lift_snd,
                ← L.cat.comp_assoc, (L.prod B.carrier (powObj L B.carrier k)).lift_snd,
                L.cat.comp_assoc, ih]
    rw [hpow (T.arity op)]

/-- The category `Mod_T(L)` of internal `T`-algebras in a lex category `L`. -/
def ModCat.{u, v} (L : LexCat.{u, v}) (T : PointedProtoSig) : Cat.{max u v, v} where
  Obj := ProtoAlg L T
  Hom := ProtoHom L T
  id := protoHomId L T
  comp := fun f g => protoHomComp L T f g
  id_comp := fun f => by
    cases f
    dsimp only [protoHomComp, protoHomId]
    congr 1
    exact L.cat.id_comp _
  comp_id := fun f => by
    cases f
    dsimp only [protoHomComp, protoHomId]
    congr 1
    exact L.cat.comp_id _
  comp_assoc := fun f g h => by
    cases f; cases g; cases h
    dsimp only [protoHomComp]
    congr 1
    exact L.cat.comp_assoc _ _ _

/-! ## 3. Pointed, Protomodular, Regular, and Homological Categories -/

/-- A zero object (both initial and terminal) in a category `C`. -/
structure ZeroObj.{u, v} (C : Cat.{u, v}) where
  obj : C.Obj
  toZero : ∀ X, C.Hom X obj
  fromZero : ∀ X, C.Hom obj X
  uniq_to : ∀ {X} (f : C.Hom X obj), f = toZero X
  uniq_from : ∀ {X} (f : C.Hom obj X), f = fromZero X

/-- The zero morphism `X → 0 → Y` in a pointed category. -/
def zeroMor.{u, v} (C : Cat.{u, v}) (Z : ZeroObj C) (X Y : C.Obj) : C.Hom X Y :=
  C.comp (Z.toZero X) (Z.fromZero Y)

/-- A kernel of `p : A → B` in a pointed category `(C, Z)`. -/
structure KernelCone.{u, v} (C : Cat.{u, v}) (Z : ZeroObj C) {A B : C.Obj} (p : C.Hom A B) where
  obj : C.Obj
  ker : C.Hom obj A
  comm : C.comp ker p = zeroMor C Z obj B
  lift : ∀ {W} (u : C.Hom W A), C.comp u p = zeroMor C Z W B → C.Hom W obj
  lift_ker : ∀ {W} (u : C.Hom W A) (h : C.comp u p = zeroMor C Z W B),
    C.comp (lift u h) ker = u
  lift_uniq : ∀ {W} (u : C.Hom W A) (h : C.comp u p = zeroMor C Z W B) (k : C.Hom W obj),
    C.comp k ker = u → k = lift u h

/--
Bourn protomodularity in a pointed finitely complete category (the Split Short Five Lemma):
for any morphism `(f, g)` between split epimorphisms `(p, s)` and `(p', s')` with kernels
`K` and `K'`, if `g` and the induced kernel morphism `k_f : K → K'` are isomorphisms,
then `f` is an isomorphism.
-/
def SatisfiesSplitShortFive.{u, v} (C : Cat.{u, v}) (Z : ZeroObj C) : Prop :=
  ∀ {A B A' B' : C.Obj}
    (p : C.Hom A B) (s : C.Hom B A) (_ : C.comp s p = C.id B)
    (p' : C.Hom A' B') (s' : C.Hom B' A') (_ : C.comp s' p' = C.id B')
    (K : KernelCone C Z p) (K' : KernelCone C Z p')
    (f : C.Hom A A') (g : C.Hom B B')
    (_ : C.comp f p' = C.comp p g) (_ : C.comp s f = C.comp g s')
    (kf : C.Hom K.obj K'.obj) (_ : C.comp kf K'.ker = C.comp K.ker f),
    IsIso C g → IsIso C kf → IsIso C f

/-- Regularity of a lex category: regular-epi/mono factorization and pullback stability of regular epis. -/
def IsRegularLex.{u, v} (L : LexCat.{u, v}) : Prop :=
  (∀ {A B : L.cat.Obj} (f : L.cat.Hom A B),
    ∃ (I : L.cat.Obj) (e : L.cat.Hom A I) (m : L.cat.Hom I B),
      L.cat.comp e m = f ∧ IsRegularEpi L.cat e ∧ IsMono L.cat m) ∧
  (∀ {A B C : L.cat.Obj} (e : L.cat.Hom A B) (g : L.cat.Hom C B),
    IsRegularEpi L.cat e → IsRegularEpi L.cat (L.pullback e g).snd)

/-- A homological category: finitely complete, pointed, Bourn protomodular, and regular. -/
def IsHomological.{u, v} (L : LexCat.{u, v}) : Prop :=
  ∃ Z : ZeroObj L.cat, SatisfiesSplitShortFive L.cat Z ∧ IsRegularLex L

/-! ## 4. Topological Spaces (`Top`) and Topological `T`-Algebras -/

/-- A topological space. -/
structure TopSpace where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (Carrier → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- Continuous map between topological spaces. -/
structure ContinuousMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous : ∀ V, Y.IsOpen V → X.IsOpen (fun x => V (toFun x))

/-- Surjective map. -/
def IsSurjective {α β : Type} (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y

/-- Open map between topological spaces. -/
def IsOpenMap {X Y : TopSpace} (f : ContinuousMap X Y) : Prop :=
  ∀ U, X.IsOpen U → Y.IsOpen (fun y => ∃ x, U x ∧ f.toFun x = y)

/-- Quotient map between topological spaces: surjective and `V` open iff `f⁻¹(V)` open. -/
def IsQuotientMap {X Y : TopSpace} (f : ContinuousMap X Y) : Prop :=
  IsSurjective f.toFun ∧ ∀ V : Y.Carrier → Prop, Y.IsOpen V ↔ X.IsOpen (fun x => V (f.toFun x))

/-- The one-point topological space (terminal object in `Top`). -/
def topUnit : TopSpace where
  Carrier := PUnit
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- Product topology on `X × Y`. -/
def topProd (X Y : TopSpace) : TopSpace where
  Carrier := X.Carrier × Y.Carrier
  IsOpen := fun W => ∀ p : X.Carrier × Y.Carrier, W p →
    ∃ (U : X.Carrier → Prop) (V : Y.Carrier → Prop),
      X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ => ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ,
    trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun W1 W2 h1 h2 p ⟨hp1, hp2⟩ => by
    rcases h1 p hp1 with ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩
    rcases h2 p hp2 with ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      X.isOpen_inter U1 U2 hU1 hU2, Y.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun q ⟨hqU1, hqU2⟩ ⟨hqV1, hqV2⟩ => ⟨hsub1 q hqU1 hqV1, hsub2 q hqU2 hqV2⟩⟩
  isOpen_sUnion := fun S hS p ⟨W, hSW, hpW⟩ => by
    rcases hS W hSW p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hSW, hsub q hqU hqV⟩⟩

/-- Subspace topology on `{x : X.Carrier // P x}` via neighborhood characterization. -/
def topSub (X : TopSpace) (P : X.Carrier → Prop) : TopSpace where
  Carrier := { x : X.Carrier // P x }
  IsOpen := fun U => ∀ x : { x // P x }, U x →
    ∃ W : X.Carrier → Prop, X.IsOpen W ∧ W x.1 ∧ ∀ y : { y // P y }, W y.1 → U y
  isOpen_univ := fun _ _ => ⟨fun _ => True, X.isOpen_univ, trivial, fun _ _ => trivial⟩
  isOpen_inter := fun U1 U2 h1 h2 x ⟨hx1, hx2⟩ => by
    rcases h1 x hx1 with ⟨W1, hW1, hxW1, hsub1⟩
    rcases h2 x hx2 with ⟨W2, hW2, hxW2, hsub2⟩
    exact ⟨fun z => W1 z ∧ W2 z, X.isOpen_inter W1 W2 hW1 hW2, ⟨hxW1, hxW2⟩,
      fun y ⟨hy1, hy2⟩ => ⟨hsub1 y hy1, hsub2 y hy2⟩⟩
  isOpen_sUnion := fun S hS x ⟨U, hSU, hxU⟩ => by
    rcases hS U hSU x hxU with ⟨W, hW, hxW, hsub⟩
    exact ⟨W, hW, hxW, fun y hyW => ⟨U, hSU, hsub y hyW⟩⟩

/-- Pullback space `X ×_Z Y` of continuous maps `f : X → Z` and `g : Y → Z`. -/
def topPullbackSpace {X Y Z : TopSpace} (f : ContinuousMap X Z) (g : ContinuousMap Y Z) : TopSpace :=
  topSub (topProd X Y) (fun p => f.toFun p.1 = g.toFun p.2)

/-- The category `Top` of topological spaces and continuous maps. -/
def topSmallCat : Cat.{1, 0} where
  Obj := TopSpace
  Hom := ContinuousMap
  id := fun X => ⟨fun x => x, fun _ hV => hV⟩
  comp := fun f g => ⟨fun x => g.toFun (f.toFun x), fun V hV => f.continuous _ (g.continuous V hV)⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun f g h => by cases f; cases g; cases h; rfl

/-- The lex category `Top` with chosen terminal space, product topologies, and pullback spaces. -/
def topLexCat : LexCat.{1, 0} where
  cat := topSmallCat
  term :=
    { obj := topUnit
      toTerm := fun X => ⟨fun _ => PUnit.unit, fun V _ => by
        have heq : (fun _ : X.Carrier => V PUnit.unit) =
            (fun x : X.Carrier => ∃ U : X.Carrier → Prop,
              (V PUnit.unit ∧ U = fun _ => True) ∧ U x) := by
          funext x
          exact propext ⟨fun hv => ⟨fun _ => True, ⟨hv, rfl⟩, trivial⟩,
            fun ⟨_, ⟨hv, _⟩, _⟩ => hv⟩
        rw [heq]
        exact X.isOpen_sUnion _ (fun U ⟨_, hU⟩ => by rw [hU]; exact X.isOpen_univ)⟩
      uniq := fun f => by
        cases f
        congr }
  prod := fun X Y =>
    { obj := topProd X Y
      fst := ⟨Prod.fst, fun U hU p hp => ⟨U, fun _ => True, hU, Y.isOpen_univ, hp, trivial, fun _ hq _ => hq⟩⟩
      snd := ⟨Prod.snd, fun V hV p hp => ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hq => hq⟩⟩
      lift := fun {Z} f g =>
        ⟨fun z => (f.toFun z, g.toFun z), fun W hW => by
          have heq : (fun z => W (f.toFun z, g.toFun z)) =
              (fun z => ∃ S, (∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧
                (∀ q, U q.1 → V q.2 → W q) ∧
                S = fun z' => U (f.toFun z') ∧ V (g.toFun z')) ∧ S z) := by
            funext z
            apply propext
            constructor
            · intro hz
              rcases hW (f.toFun z, g.toFun z) hz with ⟨U, V, hU, hV, hfz, hgz, hsub⟩
              exact ⟨_, ⟨U, V, hU, hV, hsub, rfl⟩, hfz, hgz⟩
            · rintro ⟨_, ⟨U, V, _, _, hsub, rfl⟩, hfz, hgz⟩
              exact hsub (f.toFun z, g.toFun z) hfz hgz
          rw [heq]
          exact Z.isOpen_sUnion _ (fun _ ⟨U, V, hU, hV, _, hSeq⟩ => by
            rw [hSeq]
            exact Z.isOpen_inter _ _ (f.continuous U hU) (g.continuous V hV))⟩
      lift_fst := fun f _ => by cases f; rfl
      lift_snd := fun _ g => by cases g; rfl
      lift_uniq := fun f g h hf hg => by
        cases h with
        | mk hfn hhc =>
            congr
            funext z
            have h1 : (hfn z).1 = f.toFun z := congrFun (congrArg ContinuousMap.toFun hf) z
            have h2 : (hfn z).2 = g.toFun z := congrFun (congrArg ContinuousMap.toFun hg) z
            exact Prod.ext h1 h2 }
  pullback := fun {X Y Z} f g =>
    { obj := topPullbackSpace f g
      fst := ⟨fun p => p.1.1, fun U hU p hp =>
        ⟨fun q => U q.1, fun q hq => ⟨U, fun _ => True, hU, Y.isOpen_univ, hq, trivial, fun _ hr _ => hr⟩,
         hp, fun _ hq => hq⟩⟩
      snd := ⟨fun p => p.1.2, fun V hV p hp =>
        ⟨fun q => V q.2, fun q hq => ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hq, fun _ _ hr => hr⟩,
         hp, fun _ hq => hq⟩⟩
      comm := by
        dsimp only [topSmallCat]
        congr 1
        funext p
        exact p.2
      lift := fun {W} u v huv =>
        ⟨fun w => ⟨(u.toFun w, v.toFun w), congrFun (congrArg ContinuousMap.toFun huv) w⟩,
         fun U hU => by
           have heq : (fun w => U ⟨(u.toFun w, v.toFun w), congrFun (congrArg ContinuousMap.toFun huv) w⟩) =
               (fun w => ∃ S, (∃ W1 W2, X.IsOpen W1 ∧ Y.IsOpen W2 ∧
                 (∀ y : { p : X.Carrier × Y.Carrier // f.toFun p.1 = g.toFun p.2 }, W1 y.1.1 → W2 y.1.2 → U y) ∧
                 S = fun w' => W1 (u.toFun w') ∧ W2 (v.toFun w')) ∧ S w) := by
             funext w
             apply propext
             constructor
             · intro hw
               rcases hU _ hw with ⟨W0, hW0, hwW0, hsubW0⟩
               rcases hW0 (u.toFun w, v.toFun w) hwW0 with ⟨W1, W2, hW1, hW2, huw, hvw, hsubP⟩
               exact ⟨_, ⟨W1, W2, hW1, hW2, fun y hy1 hy2 => hsubW0 y (hsubP y.1 hy1 hy2), rfl⟩, huw, hvw⟩
             · rintro ⟨_, ⟨W1, W2, _, _, hsub, rfl⟩, huw, hvw⟩
               exact hsub _ huw hvw
           rw [heq]
           exact W.isOpen_sUnion _ (fun _ ⟨W1, W2, hW1, hW2, _, hSeq⟩ => by
             rw [hSeq]
             exact W.isOpen_inter _ _ (u.continuous W1 hW1) (v.continuous W2 hW2))⟩
      lift_fst := fun u _ _ => by cases u; rfl
      lift_snd := fun _ v _ => by cases v; rfl
      lift_uniq := fun u v huv k hk1 hk2 => by
        cases k with
        | mk kfn khc =>
            congr
            funext w
            apply Subtype.ext
            have h1 : (kfn w).1.1 = u.toFun w := congrFun (congrArg ContinuousMap.toFun hk1) w
            have h2 : (kfn w).1.2 = v.toFun w := congrFun (congrArg ContinuousMap.toFun hk2) w
            exact Prod.ext h1 h2 }

/-- A topological monoid (for the non-protomodular counterexample witness). -/
structure TopMonoid where
  space : TopSpace
  one : space.Carrier
  mul : ContinuousMap (topProd space space) space
  one_mul : ∀ x, mul.toFun (one, x) = x
  mul_one : ∀ x, mul.toFun (x, one) = x
  mul_assoc : ∀ x y z, mul.toFun (mul.toFun (x, y), z) = mul.toFun (x, mul.toFun (y, z))

/-- A continuous monoid homomorphism. -/
structure TopMonoidHom (M N : TopMonoid) where
  map : ContinuousMap M.space N.space
  pres_one : map.toFun M.one = N.one
  pres_mul : ∀ x y, map.toFun (M.mul.toFun (x, y)) = N.mul.toFun (map.toFun x, map.toFun y)

/-! ## 5. Main Theorem -/

/--
**Main Theorem (MO-251597: Models of a Homological Variety in Lex Categories and `Top`)**:

1. **Protomodularity in any lex category**: For any finitely complete category `L` and any
   pointed Bourn–Janelidze protomodular signature `T`, the category `Mod_T(L)` lifts to a
   pointed finitely complete category satisfying the Split Short Five Lemma (Bourn protomodularity).
2. **General regularity / homologicality criterion**: If `L` is equipped with a pullback-stable
   class `E` of morphisms such that `E`-homomorphisms are regular epimorphisms in `Mod_T(L)` and
   every morphism in `Mod_T(L)` factors as a `T`-homomorphism in `E` followed by a monomorphism
   in `Mod_T(L)` (in particular whenever `L` is regular and creates regular epis), then `Mod_T(L)`
   is regular and hence homological.
3. **What is special about `Top` (Borceux–Clementino)**:
   - (a) Every surjective quotient `T`-homomorphism between topological `T`-algebras is
     automatically an **open map**;
   - (b) Open surjections in `Top` are pullback-stable and are quotient maps;
   - (c) `Mod_T(Top)` is **homological** (pointed, finitely complete, Bourn protomodular,
     and regular).
4. **Non-degenerate witnesses**:
   - (a) `Top` itself is **not** regular: there exist finite spaces with a quotient map whose
     pullback is not a quotient map;
   - (b) Protomodularity is essential for openness: there exists a finite topological monoid
     admitting a surjective quotient monoid homomorphism that is **not** open;
   - (c) There exist non-trivial topological `T`-algebras with `n = 1` and `n = 2` (with distinct
     `α_0 ≠ α_1`), certifying non-degeneracy of the signature and models.
-/
theorem main :
    -- Part 1: For any lex category L and pointed protomodular signature T, Mod_T(L) is
    -- lex, pointed, and Bourn protomodular (Split Short Five Lemma).
    (∀ (L : LexCat.{1, 0}) (T : PointedProtoSig),
      ∃ (ML : LexCat.{1, 0}) (Z : ZeroObj ML.cat),
        ML.cat = ModCat L T ∧ SatisfiesSplitShortFive ML.cat Z) ∧
    -- Part 2: General homologicality criterion via a pullback-stable class E of morphisms in L.
    (∀ (L : LexCat.{1, 0}) (T : PointedProtoSig)
      (E : ∀ {A B : L.cat.Obj}, L.cat.Hom A B → Prop),
      (∀ {A B C : L.cat.Obj} (e : L.cat.Hom A B) (g : L.cat.Hom C B),
        E e → E (L.pullback e g).snd) →
      (∀ {A B : ProtoAlg L T} (e : ProtoHom L T A B),
        E e.hom → IsRegularEpi (ModCat L T) e) →
      (∀ {A B : ProtoAlg L T} (f : ProtoHom L T A B),
        ∃ (I : ProtoAlg L T) (e : ProtoHom L T A I) (m : ProtoHom L T I B),
          (ModCat L T).comp e m = f ∧ E e.hom ∧ IsMono (ModCat L T) m) →
      ∃ (ML : LexCat.{1, 0}), ML.cat = ModCat L T ∧ IsHomological ML) ∧
    -- Part 3: What is special about Top (Borceux–Clementino).
    (∀ (T : PointedProtoSig),
      -- (3a) Every quotient T-homomorphism in Top is an open map.
      (∀ {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B),
        IsQuotientMap f.hom → IsOpenMap f.hom) ∧
      -- (3b) Open surjections in Top are pullback-stable and are quotient maps.
      (∀ {X Y Z : TopSpace} (e : ContinuousMap X Z) (g : ContinuousMap Y Z),
        IsSurjective e.toFun → IsOpenMap e →
        IsQuotientMap e ∧
        IsSurjective (topLexCat.pullback e g).snd.toFun ∧
        IsOpenMap (topLexCat.pullback e g).snd) ∧
      -- (3c) Mod_T(Top) is homological.
      (∃ (ML : LexCat.{1, 0}), ML.cat = ModCat topLexCat T ∧ IsHomological ML)) ∧
    -- Part 4a: Witness that Top itself is not regular (quotient map fails pullback stability).
    (∃ (A B C : TopSpace) (q : ContinuousMap A B) (g : ContinuousMap C B),
      IsQuotientMap q ∧ ¬ IsQuotientMap (topLexCat.pullback q g).snd) ∧
    -- Part 4b: Witness that non-protomodular topological monoids can have non-open quotient homs.
    (∃ (M N : TopMonoid) (f : TopMonoidHom M N),
      IsQuotientMap f.map ∧ ¬ IsOpenMap f.map) ∧
    -- Part 4c: Non-trivial n = 1 and n = 2 topological protomodular algebra witnesses.
    (∃ (T1 : PointedProtoSig) (A1 : ProtoAlg topLexCat T1),
      T1.n = 1 ∧ ∃ x y : A1.carrier.Carrier, x ≠ y) ∧
    (∃ (T2 : PointedProtoSig) (A2 : ProtoAlg topLexCat T2) (hn2 : T2.n = 2),
      ∃ (p : (topProd A2.carrier A2.carrier).Carrier),
        (A2.alpha ⟨0, by omega⟩).toFun p ≠ (A2.alpha ⟨1, by omega⟩).toFun p) := by
  sorry

end OMA.S_mo_251597
