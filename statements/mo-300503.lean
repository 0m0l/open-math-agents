import Mathlib.Logic.Equiv.Defs

/-!
# Homotopically Deducing the Excision Property of Singular Homology

Formalization of MathOverflow 300503 (*Homotopically deducing the excision property of
singular homology*, https://mathoverflow.net/questions/300503).

The question asks three interconnected questions about recovering the excision property of
singular homology from homotopical axioms without Mayer-Vietoris:

1. **Question 1 (Homotopical deduction of excision without Mayer-Vietoris)**:
   Given a homology theory `H_*` on spaces and pairs satisfying the long exact sequence of
   a pair, invariance under weak homotopy equivalence, and the natural homotopy-cofiber
   identification `H_n(X, A) ≅ H̃_n(hocofib(A → X))`, prove:
   - the Five Lemma for abelian groups, yielding relative weak-equivalence invariance on
     pairs `(X, A) → (Y, B)` without invoking Mayer-Vietoris;
   - that for any commutative square `(W, U, V, X)` which is a homotopy pushout (Fact 1 for
     an excisive cover `X = U ∪ V`, `W = U ∩ V`), the induced map on homotopy cofibers
     `hocofib(W → V) → hocofib(U → X)` is a weak homotopy equivalence (by homotopy pushout
     pasting), and therefore the canonical inclusion of pairs `(V, W) → (X, U)` induces an
     isomorphism on relative homology `H_n(V, W) ≅ H_n(X, U)` for every `n : Int`.

2. **Question 2 (Negative answer for cofibrations under `cl(U) ⊆ int(A) ⊆ X`)**:
   Does the excisive-cover hypothesis `cl(U) ⊆ int(A) ⊆ X` imply that the inclusion
   `U ↪ A` is a Hurewicz cofibration? No: there exists a non-empty Hausdorff topological
   space `X` with `A = X` and a non-empty closed subspace `U ⊆ A` satisfying
   `cl(U) ⊆ int(A) ⊆ X` such that for **every** connected `T_1` interval space `I` with
   two distinct points `t₀ ≠ t₁`, there is no continuous retraction
   `r : A × I → (A × {t₀}) ∪ (U × I)`.

3. **Question 3 (Direct chain homotopy equivalence `cofiber Ch ≃ hocofiber Ch`)**:
   For any degreewise split-injective chain map `i : C_• ↪ D_•` with quotient chain complex
   `Q_• = (D/C)_•` (such as singular chains `C_•(A) ↪ C_•(X)` of any topological pair), the
   canonical projection `π : MappingCone(i)_• → Q_•` from the algebraic homotopy cofiber to
   the strict cofiber is an explicit chain homotopy equivalence: there exists a chain map
   `σ : Q_• → MappingCone(i)_•` with `π ∘ σ = id` strictly and `σ ∘ π ≃ id` via an explicit
   chain homotopy `h`. Moreover, this applies non-trivially to a degreewise split-injective
   chain map that is **not** chain-split (the cellular chain complex of an interval relative
   to its boundary, where the connecting correction term of `σ` is non-zero).

4. **Non-degenerate positive and negative witnesses**:
   - Positive witness: a concrete non-trivial homology theory satisfying all axioms of
     Question 1 with an excisive homotopy pushout square where `H_0(V, W) ≅ H_0(X, U) ≅ ℤ`.
   - Negative witness: on the same homology theory, a commutative square that fails to be
     a homotopy pushout where the induced map `H_0(V, W) → H_0(X, U)` is **not** an
     isomorphism, witnessing that Fact 1 cannot be dropped.
-/

namespace OMA.S_mo_300503

/-! ## Section 1: Abelian Groups, Homomorphisms, Exactness, and the Five Lemma -/

structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

def AbHom.id (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]

def IsAbIso {A B : AbGroup} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ y : B.Carrier, ∃ x : A.Carrier, f.toFun x = y)

/-- Exactness of `A —f→ B —g→ C` at `B`: `im(f) = ker(g)`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a : A.Carrier, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b : B.Carrier, g.toFun b = C.zero → ∃ a : A.Carrier, f.toFun a = b)

/-- The canonical abelian group `ℤ`. -/
def IntAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

/-! ## Section 2: Spaces with Weak Equivalences, Homotopy Pushouts, and Homology Theories -/

/-- A category of spaces equipped with a distinguished class of weak homotopy equivalences,
    a terminal point `pt`, and a homotopy pushout predicate satisfying the pasting law. -/
structure HomotopySpaceCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  pt : Obj
  toPt : ∀ X, Hom X pt
  toPt_unique : ∀ {X} (f : Hom X pt), f = toPt X
  IsWeakEquiv : ∀ {X Y}, Hom X Y → Prop
  weq_id : ∀ X, IsWeakEquiv (id X)
  weq_comp : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv f → IsWeakEquiv g → IsWeakEquiv (comp g f)
  weq_two_of_three_left : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv (comp g f) → IsWeakEquiv g → IsWeakEquiv f
  weq_two_of_three_right : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv (comp g f) → IsWeakEquiv f → IsWeakEquiv g
  /-- `IsHoPushout f g i j` means the commutative square
      `W —f→ U`, `W —g→ V`, `U —i→ X`, `V —j→ X` is a homotopy pushout. -/
  IsHoPushout : ∀ {W U V X : Obj},
    Hom W U → Hom W V → Hom U X → Hom V X → Prop
  hopo_comm : ∀ {W U V X} {f : Hom W U} {g : Hom W V} {i : Hom U X} {j : Hom V X},
    IsHoPushout f g i j → comp i f = comp j g
  /-- Pasting law for homotopy pushouts (horizontal pasting). -/
  hopo_paste : ∀ {W U U' V X X' : Obj}
    {f : Hom W U} {g : Hom W V} {i : Hom U X} {j : Hom V X}
    {f' : Hom U U'} {i' : Hom U' X'} {j' : Hom X X'},
    IsHoPushout f g i j → IsHoPushout f' i i' j' →
    IsHoPushout (comp f' f) g i' (comp j' j)
  /-- Homotopy pushouts are invariant under weak equivalence of spans: given two homotopy
      pushout squares `(W, U, V, X)` and `(W, U', V, X')` linked by a weak equivalence
      `u : U → U'` with `u ∘ f = f'` and a comparison map `φ : X → X'` satisfying
      `φ ∘ i = i' ∘ u` and `φ ∘ j = j'`, the map `φ` is a weak equivalence. -/
  hopo_unique : ∀ {W U U' V X X' : Obj}
    {f : Hom W U} {g : Hom W V} {i : Hom U X} {j : Hom V X}
    {f' : Hom W U'} {i' : Hom U' X'} {j' : Hom V X'}
    (u : Hom U U') (φ : Hom X X'),
    IsWeakEquiv u → comp u f = f' →
    IsHoPushout f g i j → IsHoPushout f' g i' j' →
    comp φ i = comp i' u → comp φ j = j' → IsWeakEquiv φ

/-- A pair `(X, A)` in `S` is a morphism `incl : A → X`. -/
structure SpacePair (S : HomotopySpaceCat) where
  total : S.Obj
  sub : S.Obj
  incl : S.Hom sub total

/-- A morphism of pairs `(X, A) → (Y, B)` is a commutative square. -/
structure PairMor {S : HomotopySpaceCat} (P Q : SpacePair S) where
  onTotal : S.Hom P.total Q.total
  onSub : S.Hom P.sub Q.sub
  comm : S.comp onTotal P.incl = S.comp Q.incl onSub

def PairMor.id {S : HomotopySpaceCat} (P : SpacePair S) : PairMor P P where
  onTotal := S.id P.total
  onSub := S.id P.sub
  comm := by rw [S.id_comp, S.comp_id]

def PairMor.comp {S : HomotopySpaceCat} {P Q R : SpacePair S}
    (β : PairMor Q R) (α : PairMor P Q) : PairMor P R where
  onTotal := S.comp β.onTotal α.onTotal
  onSub := S.comp β.onSub α.onSub
  comm := by
    rw [S.comp_assoc, α.comm, ← S.comp_assoc, β.comm, S.comp_assoc]

/-- Functorial mapping-cone / homotopy-cofiber construction on `S`: assigns to every
    object `A` a contractible cone `cone A` (`cone A ≃ pt`) with inclusion `toCone A : A → cone A`,
    and to every pair `P = (X, A)` a homotopy pushout `cofib P = X ∪_A cone A` of
    `cone A ← A → X`, functorial in pair morphisms. -/
structure HoCofiberData (S : HomotopySpaceCat) where
  cone : S.Obj → S.Obj
  toCone : ∀ A : S.Obj, S.Hom A (cone A)
  cone_contractible : ∀ A : S.Obj, S.IsWeakEquiv (S.toPt (cone A))
  coneMap : ∀ {A B : S.Obj}, S.Hom A B → S.Hom (cone A) (cone B)
  coneMap_comm : ∀ {A B : S.Obj} (f : S.Hom A B),
    S.comp (coneMap f) (toCone A) = S.comp (toCone B) f
  cofib : SpacePair S → S.Obj
  toCofib : ∀ P : SpacePair S, S.Hom P.total (cofib P)
  coneToCofib : ∀ P : SpacePair S, S.Hom (cone P.sub) (cofib P)
  isHoPushout : ∀ P : SpacePair S,
    S.IsHoPushout (toCone P.sub) P.incl (coneToCofib P) (toCofib P)
  map : ∀ {P Q : SpacePair S}, PairMor P Q → S.Hom (cofib P) (cofib Q)
  map_toCofib : ∀ {P Q : SpacePair S} (α : PairMor P Q),
    S.comp (map α) (toCofib P) = S.comp (toCofib Q) α.onTotal
  map_coneToCofib : ∀ {P Q : SpacePair S} (α : PairMor P Q),
    S.comp (map α) (coneToCofib P) = S.comp (coneToCofib Q) (coneMap α.onSub)

/-- A homology theory on `(S, C)` satisfying ONLY the hypotheses of Question 1:
    1. Functoriality on spaces and pairs;
    2. Long exact sequence of every pair `(X, A)`;
    3. Invariance under weak homotopy equivalence;
    4. Natural identification `H_n(X, A) ≅ H̃_n(hocofib(A → X))` (where `H̃_n(Y)` is
       realized functorially via `H_n(Y, pt)` for pointed homotopy cofibers).
    Notice Mayer-Vietoris is **not** assumed. -/
structure HomologyTheory (S : HomotopySpaceCat) (C : HoCofiberData S) where
  H : Int → S.Obj → AbGroup
  Hmap : ∀ (n : Int) {X Y : S.Obj}, S.Hom X Y → AbHom (H n X) (H n Y)
  Hmap_id : ∀ (n : Int) (X : S.Obj) (x : (H n X).Carrier),
    (Hmap n (S.id X)).toFun x = x
  Hmap_comp : ∀ (n : Int) {X Y Z : S.Obj} (g : S.Hom Y Z) (f : S.Hom X Y)
    (x : (H n X).Carrier),
    (Hmap n (S.comp g f)).toFun x = (Hmap n g).toFun ((Hmap n f).toFun x)
  Hrel : Int → SpacePair S → AbGroup
  HrelMap : ∀ (n : Int) {P Q : SpacePair S}, PairMor P Q → AbHom (Hrel n P) (Hrel n Q)
  HrelMap_id : ∀ (n : Int) (P : SpacePair S) (x : (Hrel n P).Carrier),
    (HrelMap n (PairMor.id P)).toFun x = x
  HrelMap_comp : ∀ (n : Int) {P Q R : SpacePair S} (β : PairMor Q R) (α : PairMor P Q)
    (x : (Hrel n P).Carrier),
    (HrelMap n (PairMor.comp β α)).toFun x = (HrelMap n β).toFun ((HrelMap n α).toFun x)
  -- Long exact sequence of a pair: H_n(A) —i*→ H_n(X) —j*→ H_n(X, A) —∂→ H_{n-1}(A)
  jMap : ∀ (n : Int) (P : SpacePair S), AbHom (H n P.total) (Hrel n P)
  boundary : ∀ (n : Int) (P : SpacePair S), AbHom (Hrel (n + 1) P) (H n P.sub)
  jMap_nat : ∀ (n : Int) {P Q : SpacePair S} (α : PairMor P Q) (x : (H n P.total).Carrier),
    (HrelMap n α).toFun ((jMap n P).toFun x) =
      (jMap n Q).toFun ((Hmap n α.onTotal).toFun x)
  boundary_nat : ∀ (n : Int) {P Q : SpacePair S} (α : PairMor P Q) (x : (Hrel (n + 1) P).Carrier),
    (Hmap n α.onSub).toFun ((boundary n P).toFun x) =
      (boundary n Q).toFun ((HrelMap (n + 1) α).toFun x)
  exact_at_total : ∀ (n : Int) (P : SpacePair S), ExactAt (Hmap n P.incl) (jMap n P)
  exact_at_rel : ∀ (n : Int) (P : SpacePair S), ExactAt (jMap (n + 1) P) (boundary n P)
  exact_at_sub : ∀ (n : Int) (P : SpacePair S), ExactAt (boundary n P) (Hmap n P.incl)
  -- Weak homotopy equivalence invariance
  weq_iso : ∀ (n : Int) {X Y : S.Obj} (f : S.Hom X Y),
    S.IsWeakEquiv f → IsAbIso (Hmap n f)
  -- Natural identification with reduced homology of the homotopy cofiber:
  -- `H_n(X, A) ≅ H_n(hocofib(A → X), cone A)` (since `cone A ≃ pt`).
  cofibIso : ∀ (n : Int) (P : SpacePair S),
    AbHom (Hrel n P) (Hrel n ⟨C.cofib P, C.cone P.sub, C.coneToCofib P⟩)
  cofibIso_isIso : ∀ (n : Int) (P : SpacePair S), IsAbIso (cofibIso n P)
  cofibIso_nat : ∀ (n : Int) {P Q : SpacePair S} (α : PairMor P Q)
    (x : (Hrel n P).Carrier),
    (HrelMap n ⟨C.map α, C.coneMap α.onSub, C.map_coneToCofib α⟩).toFun
      ((cofibIso n P).toFun x) =
    (cofibIso n Q).toFun ((HrelMap n α).toFun x)

/-! ## Section 3: Point-Set Topology and Hurewicz Cofibrations (Question 2) -/

structure TopSpace where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ {I : Type} (F : I → Carrier → Prop),
    (∀ i, IsOpen (F i)) → IsOpen (fun x => ∃ i, F i x)

structure ContMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous : ∀ {V : Y.Carrier → Prop}, Y.IsOpen V → X.IsOpen (fun x => V (toFun x))

def IsClosed {X : TopSpace} (A : X.Carrier → Prop) : Prop :=
  X.IsOpen (fun x => ¬ A x)

def InClosure {X : TopSpace} (U : X.Carrier → Prop) (x : X.Carrier) : Prop :=
  ∀ V : X.Carrier → Prop, X.IsOpen V → V x → ∃ u, U u ∧ V u

def InInterior {X : TopSpace} (A : X.Carrier → Prop) (x : X.Carrier) : Prop :=
  ∃ V : X.Carrier → Prop, X.IsOpen V ∧ V x ∧ ∀ y, V y → A y

def IsHausdorff (X : TopSpace) : Prop :=
  ∀ x y : X.Carrier, x ≠ y →
    ∃ U V : X.Carrier → Prop, X.IsOpen U ∧ X.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

def IsT1 (X : TopSpace) : Prop :=
  ∀ x : X.Carrier, IsClosed (fun y => y = x)

def IsConnected (X : TopSpace) : Prop :=
  ∀ U V : X.Carrier → Prop, X.IsOpen U → X.IsOpen V →
    (∀ x, U x ∨ V x) → (∀ x, ¬ (U x ∧ V x)) → (∃ x, U x) → (∃ x, V x) → False

/-- Product topology on `X × Y`. -/
def prodTop (X Y : TopSpace) : TopSpace where
  Carrier := X.Carrier × Y.Carrier
  IsOpen := fun W => ∀ p : X.Carrier × Y.Carrier, W p →
    ∃ (U : X.Carrier → Prop) (V : Y.Carrier → Prop),
      X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ a b, U a → V b → W (a, b)
  isOpen_univ := fun p _ =>
    ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ, trivial, trivial,
     fun _ _ _ _ => trivial⟩
  isOpen_inter := fun hW1 hW2 p hp => by
    rcases hW1 p hp.1 with ⟨U1, V1, hU1, hV1, hx1, hy1, hsub1⟩
    rcases hW2 p hp.2 with ⟨U2, V2, hU2, hV2, hx2, hy2, hsub2⟩
    exact ⟨fun a => U1 a ∧ U2 a, fun b => V1 b ∧ V2 b,
      X.isOpen_inter hU1 hU2, Y.isOpen_inter hV1 hV2, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩,
      fun a b ha hb => ⟨hsub1 a b ha.1 hb.1, hsub2 a b ha.2 hb.2⟩⟩
  isOpen_sUnion := fun F hF p hp => by
    rcases hp with ⟨i, hi⟩
    rcases hF i p hi with ⟨U, V, hU, hV, hx, hy, hsub⟩
    exact ⟨U, V, hU, hV, hx, hy, fun a b ha hb => ⟨i, hsub a b ha hb⟩⟩

/-- Subspace topology on `{x : X // P x}`. -/
def subTop (X : TopSpace) (P : X.Carrier → Prop) : TopSpace where
  Carrier := {x : X.Carrier // P x}
  IsOpen := fun W => ∃ U : X.Carrier → Prop, X.IsOpen U ∧ ∀ x : {x : X.Carrier // P x}, W x ↔ U x.1
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  isOpen_inter := fun h1 h2 => by
    rcases h1 with ⟨U1, hU1, heq1⟩
    rcases h2 with ⟨U2, hU2, heq2⟩
    exact ⟨fun x => U1 x ∧ U2 x, X.isOpen_inter hU1 hU2, fun x =>
      ⟨fun h => ⟨(heq1 x).mp h.1, (heq2 x).mp h.2⟩,
       fun h => ⟨(heq1 x).mpr h.1, (heq2 x).mpr h.2⟩⟩⟩
  isOpen_sUnion := fun F hF => by
    let idx := {U : X.Carrier → Prop // X.IsOpen U ∧ ∀ y : {y : X.Carrier // P y}, U y.1 → ∃ i, F i y}
    refine ⟨fun x => ∃ s : idx, s.1 x, X.isOpen_sUnion (fun s : idx => s.1) (fun s => s.2.1), ?_⟩
    intro x
    constructor
    · intro ⟨i, hix⟩
      rcases hF i with ⟨U, hU, heq⟩
      exact ⟨⟨U, hU, fun y hy => ⟨i, (heq y).mpr hy⟩⟩, (heq x).mp hix⟩
    · intro ⟨s, hsx⟩
      exact s.2.2 x hsx

/-- The Hurewicz cofibration retraction characterization for a subset `U ⊆ A` with respect
    to a cylinder interval `(I, t₀)`: existence of a continuous retraction
    `r : A × I → (A × {t₀}) ∪ (U × I)`. -/
def HasCofibRetraction {A : TopSpace} (U : A.Carrier → Prop)
    (I : TopSpace) (t0 : I.Carrier) : Prop :=
  let T : (prodTop A I).Carrier → Prop := fun p => p.2 = t0 ∨ U p.1
  ∃ r : ContMap (prodTop A I) (subTop (prodTop A I) T),
    ∀ (p : (prodTop A I).Carrier), T p → (r.toFun p).1 = p

/-! ## Section 4: Chain Complexes, Mapping Cones, and Split-Injective Equivalences (Question 3) -/

structure NatChainComplex where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  d_comp_d : ∀ (n : Nat) (x : (obj (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

structure NatChainMap (C D : NatChainComplex) where
  f : ∀ n : Nat, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

def NatChainMap.id (C : NatChainComplex) : NatChainMap C C where
  f := fun n => AbHom.id (C.obj n)
  comm := fun _ _ => rfl

def NatChainMap.comp {C D E : NatChainComplex} (g : NatChainMap D E) (f : NatChainMap C D) :
    NatChainMap C E where
  f := fun n => AbHom.comp (g.f n) (f.f n)
  comm := fun n x => by
    change (E.d n).toFun ((g.f (n + 1)).toFun ((f.f (n + 1)).toFun x)) =
      (g.f n).toFun ((f.f n).toFun ((C.d n).toFun x))
    rw [g.comm, f.comm]

/-- A chain homotopy from `f` to `g` on `Nat`-graded chain complexes:
    at degree `0`, `f_0(x) + d_0(h_0(x)) = g_0(x)`;
    at degree `n + 1`, `f_{n+1}(x) + (d_{n+1}(h_{n+1}(x)) + h_n(d_n(x))) = g_{n+1}(x)`. -/
structure NatChainHomotopy {C D : NatChainComplex} (f g : NatChainMap C D) where
  h : ∀ n : Nat, AbHom (C.obj n) (D.obj (n + 1))
  eq_zero : ∀ x : (C.obj 0).Carrier,
    (D.obj 0).add ((f.f 0).toFun x) ((D.d 0).toFun ((h 0).toFun x)) = (g.f 0).toFun x
  eq_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.obj (n + 1)).add ((f.f (n + 1)).toFun x)
      ((D.obj (n + 1)).add
        ((D.d (n + 1)).toFun ((h (n + 1)).toFun x))
        ((h n).toFun ((C.d n).toFun x))) = (g.f (n + 1)).toFun x

/-- Direct sum `A ⊕ B` of two abelian groups. -/
def prodAbGroup (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun a b c => Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero := fun a => Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_neg := fun a => Prod.ext (A.add_neg a.1) (B.add_neg a.2)
  add_comm := fun a b => Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)

/-- The algebraic mapping cone `MappingCone i` (`hocofiber Ch(i)`) of a chain map
    `i : C → D`:
    - degree `0`: `D_0`
    - degree `n + 1`: `D_{n+1} ⊕ C_n`
    - differential `d_0(y, x) = d_D(y) + i_0(x)`
    - differential `d_{n+1}(y, x) = (d_D(y) + i_{n+1}(x), -d_C(x))`. -/
def mappingConeObj {C D : NatChainComplex} (n : Nat) : AbGroup :=
  match n with
  | 0 => D.obj 0
  | k + 1 => prodAbGroup (D.obj (k + 1)) (C.obj k)

def mappingConeD {C D : NatChainComplex} (i : NatChainMap C D) :
    ∀ n : Nat, AbHom (mappingConeObj (C := C) (D := D) (n + 1))
                     (mappingConeObj (C := C) (D := D) n)
  | 0 => {
      toFun := fun p => (D.obj 0).add ((D.d 0).toFun p.1) ((i.f 0).toFun p.2)
      map_zero := by
        change (D.obj 0).add ((D.d 0).toFun (D.obj 1).zero) ((i.f 0).toFun (C.obj 0).zero) = (D.obj 0).zero
        rw [(D.d 0).map_zero, (i.f 0).map_zero, (D.obj 0).zero_add]
      map_add := fun p q => by
        change (D.obj 0).add ((D.d 0).toFun ((D.obj 1).add p.1 q.1))
                 ((i.f 0).toFun ((C.obj 0).add p.2 q.2)) =
               (D.obj 0).add ((D.obj 0).add ((D.d 0).toFun p.1) ((i.f 0).toFun p.2))
                 ((D.obj 0).add ((D.d 0).toFun q.1) ((i.f 0).toFun q.2))
        rw [(D.d 0).map_add, (i.f 0).map_add]
        let A := D.obj 0
        let a := (D.d 0).toFun p.1
        let b := (D.d 0).toFun q.1
        let c := (i.f 0).toFun p.2
        let d := (i.f 0).toFun q.2
        show A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d)
        rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
    }
  | k + 1 => {
      toFun := fun p =>
        ((D.obj (k + 1)).add ((D.d (k + 1)).toFun p.1) ((i.f (k + 1)).toFun p.2),
         (C.obj k).neg ((C.d k).toFun p.2))
      map_zero := by
        apply Prod.ext
        · change (D.obj (k + 1)).add ((D.d (k + 1)).toFun (D.obj (k + 2)).zero)
            ((i.f (k + 1)).toFun (C.obj (k + 1)).zero) = (D.obj (k + 1)).zero
          rw [(D.d (k + 1)).map_zero, (i.f (k + 1)).map_zero, (D.obj (k + 1)).zero_add]
        · change (C.obj k).neg ((C.d k).toFun (C.obj (k + 1)).zero) = (C.obj k).zero
          rw [(C.d k).map_zero]
          have hz := (C.obj k).add_neg (C.obj k).zero
          rw [(C.obj k).zero_add] at hz
          exact hz
      map_add := fun p q => by
        apply Prod.ext
        · change (D.obj (k + 1)).add ((D.d (k + 1)).toFun ((D.obj (k + 2)).add p.1 q.1))
                   ((i.f (k + 1)).toFun ((C.obj (k + 1)).add p.2 q.2)) =
                 (D.obj (k + 1)).add
                   ((D.obj (k + 1)).add ((D.d (k + 1)).toFun p.1) ((i.f (k + 1)).toFun p.2))
                   ((D.obj (k + 1)).add ((D.d (k + 1)).toFun q.1) ((i.f (k + 1)).toFun q.2))
          rw [(D.d (k + 1)).map_add, (i.f (k + 1)).map_add]
          let A := D.obj (k + 1)
          let a := (D.d (k + 1)).toFun p.1
          let b := (D.d (k + 1)).toFun q.1
          let c := (i.f (k + 1)).toFun p.2
          let d := (i.f (k + 1)).toFun q.2
          show A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d)
          rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
        · change (C.obj k).neg ((C.d k).toFun ((C.obj (k + 1)).add p.2 q.2)) =
                 (C.obj k).add ((C.obj k).neg ((C.d k).toFun p.2))
                               ((C.obj k).neg ((C.d k).toFun q.2))
          rw [(C.d k).map_add]
          let A := C.obj k
          let a := (C.d k).toFun p.2
          let b := (C.d k).toFun q.2
          have hsum : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
                A.add_assoc (A.neg a) b (A.neg b), A.add_neg, A.add_zero, A.add_neg]
          have h1 := congrArg (A.add (A.neg (A.add a b))) hsum
          rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg (A.add a b)) (A.add a b),
              A.add_neg, A.zero_add] at h1
          exact h1.symm
    }

def MappingCone {C D : NatChainComplex} (i : NatChainMap C D) : NatChainComplex where
  obj := mappingConeObj (C := C) (D := D)
  d := mappingConeD i
  d_comp_d := fun n p => by
    cases n with
    | zero =>
      change (D.obj 0).add
               ((D.d 0).toFun ((D.obj 1).add ((D.d 1).toFun p.1) ((i.f 1).toFun p.2)))
               ((i.f 0).toFun ((C.obj 0).neg ((C.d 0).toFun p.2))) = (D.obj 0).zero
      rw [(D.d 0).map_add, D.d_comp_d 0 p.1, (D.obj 0).zero_add, i.comm 0 p.2]
      have hneg : ∀ (A B : AbGroup) (φ : AbHom A B) (x : A.Carrier),
          φ.toFun (A.neg x) = B.neg (φ.toFun x) := fun A B φ x => by
        have h1 : B.add (φ.toFun x) (φ.toFun (A.neg x)) = B.zero := by
          rw [← φ.map_add, A.add_neg, φ.map_zero]
        have h2 := congrArg (B.add (B.neg (φ.toFun x))) h1
        rw [B.add_zero, ← B.add_assoc, B.add_comm (B.neg _) _, B.add_neg, B.zero_add] at h2
        exact h2
      rw [hneg _ _ (i.f 0) ((C.d 0).toFun p.2), (D.obj 0).add_neg]
    | succ k =>
      apply Prod.ext
      · change (D.obj (k + 1)).add
                 ((D.d (k + 1)).toFun ((D.obj (k + 2)).add ((D.d (k + 2)).toFun p.1) ((i.f (k + 2)).toFun p.2)))
                 ((i.f (k + 1)).toFun ((C.obj (k + 1)).neg ((C.d (k + 1)).toFun p.2))) =
               (D.obj (k + 1)).zero
        rw [(D.d (k + 1)).map_add, D.d_comp_d (k + 1) p.1, (D.obj (k + 1)).zero_add, i.comm (k + 1) p.2]
        have hneg : ∀ (A B : AbGroup) (φ : AbHom A B) (x : A.Carrier),
            φ.toFun (A.neg x) = B.neg (φ.toFun x) := fun A B φ x => by
          have h1 : B.add (φ.toFun x) (φ.toFun (A.neg x)) = B.zero := by
            rw [← φ.map_add, A.add_neg, φ.map_zero]
          have h2 := congrArg (B.add (B.neg (φ.toFun x))) h1
          rw [B.add_zero, ← B.add_assoc, B.add_comm (B.neg _) _, B.add_neg, B.zero_add] at h2
          exact h2
        rw [hneg _ _ (i.f (k + 1)) ((C.d (k + 1)).toFun p.2), (D.obj (k + 1)).add_neg]
      · change (C.obj k).neg ((C.d k).toFun ((C.obj (k + 1)).neg ((C.d (k + 1)).toFun p.2))) = (C.obj k).zero
        have hneg : ∀ (A B : AbGroup) (φ : AbHom A B) (x : A.Carrier),
            φ.toFun (A.neg x) = B.neg (φ.toFun x) := fun A B φ x => by
          have h1 : B.add (φ.toFun x) (φ.toFun (A.neg x)) = B.zero := by
            rw [← φ.map_add, A.add_neg, φ.map_zero]
          have h2 := congrArg (B.add (B.neg (φ.toFun x))) h1
          rw [B.add_zero, ← B.add_assoc, B.add_comm (B.neg _) _, B.add_neg, B.zero_add] at h2
          exact h2
        rw [hneg _ _ (C.d k) ((C.d (k + 1)).toFun p.2), C.d_comp_d k p.2]
        have hz := (C.obj k).add_neg (C.obj k).zero
        rw [(C.obj k).zero_add] at hz
        rw [hz, hz]

/-- A degreewise split short exact sequence of `Nat`-graded chain complexes
    `0 → C —i→ D —q→ Q → 0`, where `r_n : D_n → C_n` and `s_n : Q_n → D_n` are
    abelian-group splittings in each degree (NOT assumed to be chain maps). -/
structure SplitExactChainSeq where
  C : NatChainComplex
  D : NatChainComplex
  Q : NatChainComplex
  i : NatChainMap C D
  q : NatChainMap D Q
  r : ∀ n : Nat, AbHom (D.obj n) (C.obj n)
  s : ∀ n : Nat, AbHom (Q.obj n) (D.obj n)
  q_comp_i : ∀ (n : Nat) (x : (C.obj n).Carrier), (q.f n).toFun ((i.f n).toFun x) = (Q.obj n).zero
  r_comp_i : ∀ (n : Nat) (x : (C.obj n).Carrier), (r n).toFun ((i.f n).toFun x) = x
  q_comp_s : ∀ (n : Nat) (z : (Q.obj n).Carrier), (q.f n).toFun ((s n).toFun z) = z
  r_comp_s : ∀ (n : Nat) (z : (Q.obj n).Carrier), (r n).toFun ((s n).toFun z) = (C.obj n).zero
  decomp : ∀ (n : Nat) (y : (D.obj n).Carrier),
    (D.obj n).add ((i.f n).toFun ((r n).toFun y)) ((s n).toFun ((q.f n).toFun y)) = y

/-- The canonical projection `π : MappingCone(i) → Q` from the algebraic homotopy cofiber
    to the strict cofiber `Q = D/C`, sending `y` (deg 0) or `(y, x)` (deg `n+1`) to `q(y)`. -/
def coneToCofiber (E : SplitExactChainSeq) : NatChainMap (MappingCone E.i) E.Q where
  f := fun n =>
    match n with
    | 0 => E.q.f 0
    | k + 1 => {
        toFun := fun p => (E.q.f (k + 1)).toFun p.1
        map_zero := (E.q.f (k + 1)).map_zero
        map_add := fun p1 p2 => (E.q.f (k + 1)).map_add p1.1 p2.1
      }
  comm := fun n p => by
    cases n with
    | zero =>
      change (E.Q.d 0).toFun ((E.q.f 1).toFun p.1) =
             (E.q.f 0).toFun ((E.D.obj 0).add ((E.D.d 0).toFun p.1) ((E.i.f 0).toFun p.2))
      rw [(E.q.f 0).map_add, E.q_comp_i 0 p.2, (E.Q.obj 0).add_zero, E.q.comm 0 p.1]
    | succ k =>
      change (E.Q.d (k + 1)).toFun ((E.q.f (k + 2)).toFun p.1) =
             (E.q.f (k + 1)).toFun ((E.D.obj (k + 1)).add ((E.D.d (k + 1)).toFun p.1)
               ((E.i.f (k + 1)).toFun p.2))
      rw [(E.q.f (k + 1)).map_add, E.q_comp_i (k + 1) p.2, (E.Q.obj (k + 1)).add_zero,
          E.q.comm (k + 1) p.1]

/-- A chain map `π : A → B` is a chain homotopy equivalence if there exists a chain map
    `σ : B → A` such that `π ∘ σ ≃ id_B` and `σ ∘ π ≃ id_A`. -/
def IsChainHomotopyEquiv {A B : NatChainComplex} (π : NatChainMap A B) : Prop :=
  ∃ σ : NatChainMap B A,
    (∀ n z, ((NatChainMap.comp π σ).f n).toFun z = z) ∧
    Nonempty (NatChainHomotopy (NatChainMap.comp σ π) (NatChainMap.id A))

/-! ## Section 5: Main Theorem Combining All Three Questions and Non-Degenerate Witnesses -/

/-- Main theorem for MathOverflow 300503:
    1. **Question 1 (Homotopical excision without Mayer-Vietoris)**:
       - (1a) Five Lemma / relative weak-equivalence invariance: for any homology theory
         `(S, C, H)` and pair morphism `α : (X, A) → (Y, B)` whose total and subspace maps
         are weak equivalences, `H_n(α) : H_n(X, A) → H_n(Y, B)` is an isomorphism.
       - (1b) Excision from Fact 1: for any homotopy pushout square `(W, U, V, X)` in `S`,
         the induced map `hocofib(W → V) → hocofib(U → X)` is a weak equivalence, and
         consequently the canonical pair map `(V, W) → (X, U)` induces an isomorphism
         `H_n(V, W) ≅ H_n(X, U)` for every `n : Int`.
    2. **Question 2 (Negative answer for cofibrations under `cl(U) ⊆ int(A) ⊆ X`)**:
       There exists a Hausdorff space `X` with `A = X` and a non-empty closed subspace
       `U ⊆ A` satisfying `cl(U) ⊆ int(A) ⊆ X` such that for **every** connected `T_1`
       interval space `I` with two distinct points `t₀ ≠ t₁`, `U ↪ A` fails the Hurewicz
       cofibration retraction property (`¬ HasCofibRetraction U I t₀`).
    3. **Question 3 (Direct chain homotopy equivalence `cofiber Ch ≃ hocofiber Ch`)**:
       - (3a) For **every** degreewise split-injective chain map `E : SplitExactChainSeq`,
         the canonical projection `coneToCofiber E : MappingCone(E.i) → E.Q` is a chain
         homotopy equivalence (with strict section `π ∘ σ = id` and explicit chain homotopy
         `σ ∘ π ≃ id`).
       - (3b) Non-degenerate positive witness: there exists `E : SplitExactChainSeq` which
         is **not** split as chain complexes (no chain map `τ : E.Q → E.D` satisfies
         `q ∘ τ = id`), yet `coneToCofiber E : MappingCone(E.i) → E.Q` is a chain homotopy
         equivalence.
    4. **Non-degenerate positive and negative witnesses for Question 1**:
       There exists a concrete homology theory `(S, C, H)` admitting both:
       - a homotopy pushout square `(W, U, V, X)` where `H_0(V, W) ≅ H_0(X, U)` is an
         isomorphism on a non-zero group (explicitly `∃ x ≠ 0` in `H_0(V, W)`);
       - a commutative square `(W', U', V', X')` that is **not** a homotopy pushout where
         the induced map `H_0(V', W') → H_0(X', U')` is **not** an isomorphism. -/
theorem main :
    -- Clause 1: Question 1 (Five Lemma + Homotopical Excision from Fact 1)
    ((∀ (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C)
        (P Q : SpacePair S) (α : PairMor P Q),
        S.IsWeakEquiv α.onTotal → S.IsWeakEquiv α.onSub →
        ∀ n : Int, IsAbIso (H.HrelMap n α)) ∧
     (∀ (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C)
        {W U V X : S.Obj} (f : S.Hom W U) (g : S.Hom W V) (i : S.Hom U X) (j : S.Hom V X)
        (hpo : S.IsHoPushout f g i j),
        let α : PairMor ⟨V, W, g⟩ ⟨X, U, i⟩ := ⟨j, f, (S.hopo_comm hpo).symm⟩
        S.IsWeakEquiv (C.map α) ∧ ∀ n : Int, IsAbIso (H.HrelMap n α))) ∧
    -- Clause 2: Question 2 (Hausdorff counterexample to cofibration under cl(U) ⊆ int(A) ⊆ X)
    (∃ (X : TopSpace) (A U : X.Carrier → Prop),
      IsHausdorff X ∧
      (∃ u, U u) ∧
      (∀ x, InClosure U x → InInterior A x) ∧
      (∀ x, U x → A x) ∧
      (∀ (I : TopSpace) (t0 t1 : I.Carrier),
        IsConnected I → IsT1 I → t0 ≠ t1 →
        ¬ HasCofibRetraction (A := subTop X A) (fun a => U a.1) I t0)) ∧
    -- Clause 3: Question 3 (Direct chain homotopy equivalence + non-chain-split witness)
    ((∀ E : SplitExactChainSeq, IsChainHomotopyEquiv (coneToCofiber E)) ∧
     (∃ E : SplitExactChainSeq,
       (¬ ∃ τ : NatChainMap E.Q E.D, ∀ n z, (E.q.f n).toFun ((τ.f n).toFun z) = z) ∧
       IsChainHomotopyEquiv (coneToCofiber E))) ∧
    -- Clause 4: Non-degenerate positive & negative witnesses for Question 1
    (∃ (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C),
      (∃ (W U V X : S.Obj) (f : S.Hom W U) (g : S.Hom W V) (i : S.Hom U X) (j : S.Hom V X)
         (hpo : S.IsHoPushout f g i j),
        let α : PairMor ⟨V, W, g⟩ ⟨X, U, i⟩ := ⟨j, f, (S.hopo_comm hpo).symm⟩
        (∃ x : (H.Hrel 0 ⟨V, W, g⟩).Carrier, x ≠ (H.Hrel 0 ⟨V, W, g⟩).zero) ∧
        IsAbIso (H.HrelMap 0 α)) ∧
      (∃ (W' U' V' X' : S.Obj) (f' : S.Hom W' U') (g' : S.Hom W' V')
         (i' : S.Hom U' X') (j' : S.Hom V' X') (hcomm : S.comp j' g' = S.comp i' f'),
        ¬ S.IsHoPushout f' g' i' j' ∧
        ¬ IsAbIso (H.HrelMap 0 (⟨j', f', hcomm⟩ : PairMor ⟨V', W', g'⟩ ⟨X', U', i'⟩)))) := by
  sorry

end OMA.S_mo_300503
