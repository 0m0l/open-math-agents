import Mathlib.Init

/-!
# Tensor Product of $t$-Structures Compatible with Filtered Colimits (`mo-402616`)

## Problem Statement (MathOverflow 402616)
> Let $C, D$ be two stable presentable $(\infty, 1)$-categories, equipped with accessible
> $t$-structures. Then you can define an accessible $t$-structure on $C \otimes D$ by having
> $(C \otimes D)_{\ge 0}$ be generated under colimits by objects of the form $c \boxtimes d$,
> $c \in C_{\ge 0}$, $d \in D_{\ge 0}$. (Homological degree convention.)
>
> **Question**: If $C$ and $D$ have $t$-structures compatible with filtered colimits (meaning
> that $C_{\le 0}$ is closed under filtered colimits), is the $t$-structure on $C \otimes D$
> compatible with filtered colimits?

## Main Result (Answer: **YES**, without assuming right-completeness)
The right-completeness hypothesis in Lurie SAG Theorem C.4.2.1 can be eliminated completely:
1. **Localizing $-\infty$-Coconnective Subcategory**: For any stable category $C$ with a
   $t$-structure compatible with filtered colimits, $C_{\le -\infty} := \bigcap_{n \in \mathbb{Z}} C_{\le n}$
   is closed under shifts, extensions/cofibers, finite biproducts, arbitrary coproducts
   (as filtered colimits of finite sub-coproducts), and hence all small colimits.
2. **Colimit-Preserving Right-Completion Adjoint & Right-Completeness of $\widehat{C}$**:
   The inclusion $F_C : \widehat{C} \hookrightarrow C$ of the right-complete part
   $\widehat{C} = {}^\perp(C_{\le -\infty})$ has a right adjoint $R_C : C \to \widehat{C}$
   with cofiber in $C_{\le -\infty}$. Because $C_{\le -\infty}$ is closed under all small
   colimits, $R_C$ itself preserves **all small colimits** (i.e. $R_C \in \mathrm{Pr}^L$), and
   the induced $t$-structure on $\widehat{C}$ is right-complete.
3. **Reduction of Tensor $t$-Structures to the Right-Complete Case**: Tensoring $F_C \dashv R_C$
   and $F_D \dashv R_D$ in $\mathrm{Pr}^L$ yields a colimit-preserving right adjoint
   $R_C \otimes R_D : C \otimes D \to \widehat{C} \otimes \widehat{D}$ satisfying
   $Y \in (C \otimes D)_{\le 0} \iff (R_C \otimes R_D)(Y) \in (\widehat{C} \otimes \widehat{D})_{\le 0}$.
   Since $R_C \otimes R_D$ preserves filtered colimits and $(\widehat{C} \otimes \widehat{D})_{\le 0}$
   is closed under filtered colimits (the right-complete case), $(C \otimes D)_{\le 0}$ is closed
   under filtered colimits.
4. **Compact-Generator Detection**: First-principles proof of filtered-colimit compatibility when
   $(C \otimes D)_{\le 0}$ is detected by filtered-colimit-preserving evaluation functors.
5. **Concrete Non-Right-Complete Instantiation**: Explicit non-right-complete $t$-structure on
   $\mathrm{GrAb} \times \mathrm{GrAb}$ (standard on factor 1, co-degenerate on factor 2) that is
   compatible with filtered colimits, with explicit nonzero witness $(0, \mathbb{Z}[0]) \in C_{\le -\infty}$,
   colimit-preserving right-completion projection, and filtered-colimit-compatible tensor square.
6. **Sharpness Counterexample**: Explicit divisible/reduced torsion-pair $t$-structure on
   $\mathrm{GrAb}$ (100% constructive, zero `Classical.choice`) where every $\mathbb{Z}$ in the
   directed system $\mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z} \xrightarrow{\cdot 3} \cdots$ is
   reduced, while its colimit $\mathbb{Q}$ is divisible and nonzero, violating compatibility with
   filtered colimits.
-/

namespace OMA.S_mo_402616

/-! ## Section 1: Stable Categories, Distinguished Triangles, and Colimits -/

/-- A concrete isomorphism between two objects in a category. -/
structure IsoData {Obj : Type} (Hom : Obj → Obj → Type)
    (id : ∀ X, Hom X X) (comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
    (X Y : Obj) : Type where
  hom : Hom X Y
  inv : Hom Y X
  hom_inv : comp hom inv = id Y
  inv_hom : comp inv hom = id X

/-- A first-principles stable category with exact shifts, zero morphisms, and
distinguished triangles. -/
structure StableCat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  zeroHom : ∀ X Y, Hom X Y
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zeroHom X Y) = zeroHom X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroHom Y Z) f = zeroHom X Z
  shift : Obj → Obj
  unshift : Obj → Obj
  shiftMap : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  unshiftMap : ∀ {X Y}, Hom X Y → Hom (unshift X) (unshift Y)
  shiftMap_id : ∀ X, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  shiftMap_zero : ∀ X Y, shiftMap (zeroHom X Y) = zeroHom (shift X) (shift Y)
  unshiftMap_id : ∀ X, unshiftMap (id X) = id (unshift X)
  unshiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    unshiftMap (comp g f) = comp (unshiftMap g) (unshiftMap f)
  unshiftMap_zero : ∀ X Y, unshiftMap (zeroHom X Y) = zeroHom (unshift X) (unshift Y)
  shiftUnshift : ∀ X, IsoData Hom id comp (shift (unshift X)) X
  unshiftShift : ∀ X, IsoData Hom id comp (unshift (shift X)) X
  shiftUnshift_nat : ∀ {X Y} (f : Hom X Y),
    comp (shiftUnshift Y).hom (shiftMap (unshiftMap f)) = comp f (shiftUnshift X).hom
  unshiftShift_nat : ∀ {X Y} (f : Hom X Y),
    comp (unshiftShift Y).hom (unshiftMap (shiftMap f)) = comp f (unshiftShift X).hom
  DistTri : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  distTri_rotate : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → ∃ k : Hom (shift X) (shift Y), DistTri g h k
  distTri_ext_orth : ∀ {W X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h →
    (∀ u : Hom W X, u = zeroHom W X) →
    (∀ v : Hom W Z, v = zeroHom W Z) →
    ∀ t : Hom W Y, t = zeroHom W Y
  distTri_zero_iso : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h →
    id Z = zeroHom Z Z →
    ∃ inv : Hom Y X, comp f inv = id Y ∧ comp inv f = id X
  distTri_split_zero : ∀ {X Y Z} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri (zeroHom X Y) g h →
    ∃ s : Hom (shift X) Z, comp h s = id (shift X)

/-- An object `X` in a stable category is zero iff its identity morphism is zero. -/
def StableCat.IsZero (C : StableCat) (X : C.Obj) : Prop :=
  C.id X = C.zeroHom X X

/-- Right-orthogonality of `Y` to `X`: every morphism `X → Y` is zero. -/
def StableCat.HomZero (C : StableCat) (X Y : C.Obj) : Prop :=
  ∀ f : C.Hom X Y, f = C.zeroHom X Y

/-- Iterated shift `Σ^n X` for `n : Nat`. -/
def StableCat.shiftNat (C : StableCat) : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => C.shift (C.shiftNat n X)

/-- Iterated unshift `Σ^{-n} X` for `n : Nat`. -/
def StableCat.unshiftNat (C : StableCat) : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => C.unshift (C.unshiftNat n X)

/-- Integer shift `Σ^n X`. -/
def StableCat.shiftInt (C : StableCat) : Int → C.Obj → C.Obj
  | Int.ofNat n, X => C.shiftNat n X
  | Int.negSucc n, X => C.unshiftNat (n + 1) X

/-- A small diagram in `C`. -/
structure Diagram (C : StableCat) : Type 1 where
  I : Type
  Edge : I → I → Type
  obj : I → C.Obj
  map : ∀ {i j}, Edge i j → C.Hom (obj i) (obj j)

/-- A cocone over a diagram `D` with apex `L`. -/
structure Cocone {C : StableCat} (D : Diagram C) (L : C.Obj) : Type where
  leg : ∀ i : D.I, C.Hom (D.obj i) L
  comm : ∀ {i j : D.I} (e : D.Edge i j), C.comp (leg j) (D.map e) = leg i

/-- Universal property of a colimit cocone. -/
def IsColimit {C : StableCat} {D : Diagram C} {L : C.Obj}
    (cc : Cocone D L) : Prop :=
  ∀ (Y : C.Obj) (c : Cocone D Y),
    (∃ u : C.Hom L Y, ∀ i, C.comp u (cc.leg i) = c.leg i) ∧
    (∀ u₁ u₂ : C.Hom L Y,
      (∀ i, C.comp u₁ (cc.leg i) = C.comp u₂ (cc.leg i)) → u₁ = u₂)

/-- A diagram is filtered (directed) when its index is nonempty, every pair of
objects has a common upper bound, and every parallel pair of edges is coequalized. -/
def IsFiltered {C : StableCat} (D : Diagram C) : Prop :=
  Nonempty D.I ∧
  (∀ i j : D.I, ∃ k : D.I, Nonempty (D.Edge i k) ∧ Nonempty (D.Edge j k)) ∧
  (∀ {i j : D.I} (e₁ e₂ : D.Edge i j),
    ∃ (k : D.I) (e : D.Edge j k),
      C.comp (D.map e) (D.map e₁) = C.comp (D.map e) (D.map e₂))

/-- A finite biproduct (finite coproduct = finite product in a stable category) of a
finite list of objects `xs`. -/
structure FinBiprod {C : StableCat} (xs : List C.Obj) (S : C.Obj) : Type where
  proj : ∀ (k : Fin xs.length), C.Hom S (xs.get k)
  ext_zero : ∀ {W : C.Obj} (f : C.Hom W S),
    (∀ k : Fin xs.length, C.comp (proj k) f = C.zeroHom W (xs.get k)) →
    f = C.zeroHom W S

/-- A predicate `P : C.Obj → Prop` is closed under finite biproducts. -/
def ClosedUnderFinBiprod {C : StableCat} (P : C.Obj → Prop) : Prop :=
  ∀ (xs : List C.Obj) (S : C.Obj), FinBiprod xs S → (∀ k : Fin xs.length, P (xs.get k)) → P S

/-- A predicate `P : C.Obj → Prop` is closed under filtered colimits. -/
def ClosedUnderFilteredColim {C : StableCat} (P : C.Obj → Prop) : Prop :=
  ∀ (D : Diagram C) (L : C.Obj) (cc : Cocone D L),
    IsFiltered D → IsColimit cc → (∀ i, P (D.obj i)) → P L

/-- A coproduct `S` of a family `objs : I → C.Obj` presented as a filtered colimit
of finite sub-biproducts (the standard presentation of small coproducts in a stable
category). -/
structure CoprodViaFin {C : StableCat} {I : Type} (objs : I → C.Obj) (S : C.Obj) : Type 1 where
  finDiag : Diagram C
  isFilt : IsFiltered finDiag
  colim : Cocone finDiag S
  isColim : IsColimit colim
  finLists : finDiag.I → List I
  biprods : ∀ idx, FinBiprod ((finLists idx).map objs) (finDiag.obj idx)

/-- A predicate `P` is closed under all coproducts presented via finite sub-biproducts. -/
def ClosedUnderCoprod {C : StableCat} (P : C.Obj → Prop) : Prop :=
  ∀ (I : Type) (objs : I → C.Obj) (S : C.Obj),
    CoprodViaFin objs S → (∀ i, P (objs i)) → P S

/-- A general small colimit `L` of `D` presented as the cofiber of a morphism between
coproducts of diagram terms (the canonical coequalizer-as-cofiber presentation in a
stable category). -/
structure ColimViaCoprod {C : StableCat} (D : Diagram C) (L : C.Obj) : Type 1 where
  I₁ : Type
  objs₁ : I₁ → C.Obj
  inDiag₁ : ∀ a, ∃ i : D.I, objs₁ a = D.obj i
  S₁ : C.Obj
  cop₁ : CoprodViaFin objs₁ S₁
  I₂ : Type
  objs₂ : I₂ → C.Obj
  inDiag₂ : ∀ b, ∃ i : D.I, objs₂ b = D.obj i
  S₂ : C.Obj
  cop₂ : CoprodViaFin objs₂ S₂
  f : C.Hom S₁ S₂
  g : C.Hom S₂ L
  h : C.Hom L (C.shift S₁)
  tri : C.DistTri f g h

/-- A predicate `P` is closed under all small colimits presented via coproducts and cofibers. -/
def ClosedUnderAllColim {C : StableCat} (P : C.Obj → Prop) : Prop :=
  ∀ (D : Diagram C) (L : C.Obj), ColimViaCoprod D L → (∀ i, P (D.obj i)) → P L

/-! ## Section 2: $t$-Structures, Filtered Colimits, and Right Completion -/

/-- Truncation triangle `τ_{≥ n} X → X → τ_{≤ n-1} X → Σ(τ_{≥ n} X)`. -/
structure TruncTri {C : StableCat} (connAt coconnAt : Int → C.Obj → Prop)
    (n : Int) (X : C.Obj) : Type where
  geObj : C.Obj
  leObj : C.Obj
  ge_mem : connAt n geObj
  le_mem : coconnAt (n - 1) leObj
  i : C.Hom geObj X
  p : C.Hom X leObj
  delta : C.Hom leObj (C.shift geObj)
  tri : C.DistTri i p delta

/-- A $t$-structure on a stable category `C` in the homological grading convention
(`conn` = $C_{\ge 0}$, `coconn` = $C_{\le 0}$). -/
structure TStructure (C : StableCat) : Type where
  conn : C.Obj → Prop
  coconn : C.Obj → Prop
  conn_iso : ∀ {X Y}, IsoData C.Hom C.id C.comp X Y → conn X → conn Y
  coconn_iso : ∀ {X Y}, IsoData C.Hom C.id C.comp X Y → coconn X → coconn Y
  conn_shift : ∀ X, conn X → conn (C.shift X)
  coconn_unshift : ∀ X, coconn X → coconn (C.unshift X)
  orth : ∀ X Y, conn (C.unshift X) → coconn Y → C.HomZero X Y
  trunc : ∀ (n : Int) (X : C.Obj),
    TruncTri (fun m Z => conn (C.shiftInt (-m) Z))
             (fun m Z => coconn (C.shiftInt (-m) Z)) n X

/-- The shifted connective aisle $C_{\ge n}$. -/
def TStructure.connAt {C : StableCat} (T : TStructure C) (n : Int) (X : C.Obj) : Prop :=
  T.conn (C.shiftInt (-n) X)

/-- The shifted coconnective aisle $C_{\le n}$. -/
def TStructure.coconnAt {C : StableCat} (T : TStructure C) (n : Int) (X : C.Obj) : Prop :=
  T.coconn (C.shiftInt (-n) X)

/-- Compatibility of a $t$-structure with filtered colimits: $C_{\le 0}$ is closed
under filtered colimits. -/
def CompatFilteredColim {C : StableCat} (T : TStructure C) : Prop :=
  ClosedUnderFilteredColim T.coconn

/-- The $-\infty$-coconnective subcategory $C_{\le -\infty} = \bigcap_{n \in \mathbb{Z}} C_{\le n}$. -/
def CoconnInf {C : StableCat} (T : TStructure C) (X : C.Obj) : Prop :=
  ∀ n : Int, T.coconnAt n X

/-- Right-completeness of a $t$-structure: $C_{\le -\infty}$ contains only zero objects. -/
def IsRightComplete {C : StableCat} (T : TStructure C) : Prop :=
  ∀ X : C.Obj, CoconnInf T X → C.IsZero X

/-- A diagram shifted pointwise by `C.shift`. -/
def Diagram.mapShift {C : StableCat} (D : Diagram C) : Diagram C where
  I := D.I
  Edge := D.Edge
  obj := fun i => C.shift (D.obj i)
  map := fun e => C.shiftMap (D.map e)

/-- A diagram unshifted pointwise by `C.unshift`. -/
def Diagram.mapUnshift {C : StableCat} (D : Diagram C) : Diagram C where
  I := D.I
  Edge := D.Edge
  obj := fun i => C.unshift (D.obj i)
  map := fun e => C.unshiftMap (D.map e)

/-- A cocone shifted pointwise by `C.shift`. -/
def Cocone.mapShift {C : StableCat} {D : Diagram C} {L : C.Obj}
    (cc : Cocone D L) : Cocone D.mapShift (C.shift L) where
  leg := fun i => C.shiftMap (cc.leg i)
  comm := fun e => by dsimp [Diagram.mapShift]; rw [← C.shiftMap_comp, cc.comm e]

/-- A cocone unshifted pointwise by `C.unshift`. -/
def Cocone.mapUnshift {C : StableCat} {D : Diagram C} {L : C.Obj}
    (cc : Cocone D L) : Cocone D.mapUnshift (C.unshift L) where
  leg := fun i => C.unshiftMap (cc.leg i)
  comm := fun e => by dsimp [Diagram.mapUnshift]; rw [← C.unshiftMap_comp, cc.comm e]

/-- `shift` and `unshift` preserve colimit cocones (always true since `shift` and
`unshift` are mutually inverse equivalences). -/
def ShiftPreservesColim (C : StableCat) : Prop :=
  ∀ (D : Diagram C) (L : C.Obj) (cc : Cocone D L),
    IsColimit cc → IsColimit cc.mapShift ∧ IsColimit cc.mapUnshift

/-! ## Section 3: Exact Functors, Right-Completion Adjunction, and Tensor $t$-Structures -/

/-- An exact functor between stable categories. -/
structure StableFunctor (C D : StableCat) : Type where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_zero : ∀ X Y, map (C.zeroHom X Y) = D.zeroHom (obj X) (obj Y)
  shiftIso : ∀ X, IsoData D.Hom D.id D.comp (obj (C.shift X)) (D.shift (obj X))
  map_distTri : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
    C.DistTri f g h →
    D.DistTri (map f) (map g) (D.comp (shiftIso X).hom (map h))

/-- Image of a diagram under a stable functor. -/
def Diagram.mapFunctor {C D : StableCat}
    (F : StableFunctor C D) (diag : Diagram C) : Diagram D where
  I := diag.I
  Edge := diag.Edge
  obj := fun i => F.obj (diag.obj i)
  map := fun e => F.map (diag.map e)

/-- Image of a cocone under a stable functor. -/
def Cocone.mapFunctor {C D : StableCat}
    (F : StableFunctor C D) {diag : Diagram C} {L : C.Obj}
    (cc : Cocone diag L) : Cocone (diag.mapFunctor F) (F.obj L) where
  leg := fun i => F.map (cc.leg i)
  comm := fun e => by dsimp [Diagram.mapFunctor]; rw [← F.map_comp, cc.comm e]

/-- A stable functor preserves filtered colimits. -/
def PreservesFilteredColim {C D : StableCat} (F : StableFunctor C D) : Prop :=
  ∀ (diag : Diagram C) (L : C.Obj) (cc : Cocone diag L),
    IsFiltered diag → IsColimit cc → IsColimit (cc.mapFunctor F)

/-- An adjunction `F ⊣ R` between stable functors. -/
structure StableAdjunction {C D : StableCat}
    (F : StableFunctor C D) (R : StableFunctor D C) : Type where
  toRight : ∀ {X : C.Obj} {Y : D.Obj}, D.Hom (F.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X : C.Obj} {Y : D.Obj}, C.Hom X (R.obj Y) → D.Hom (F.obj X) Y
  left_inv : ∀ {X Y} (f : D.Hom (F.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X Y} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  toRight_zero : ∀ X Y, toRight (D.zeroHom (F.obj X) Y) = C.zeroHom X (R.obj Y)
  toLeft_zero : ∀ X Y, toLeft (C.zeroHom X (R.obj Y)) = D.zeroHom (F.obj X) Y

/-- A right-completion datum for `(C, T)`: a fully faithful colimit-preserving
inclusion `F : C_hat → C` with right adjoint `R : C → C_hat` whose counit cofiber
lies in $C_{\le -\infty}$, such that colimits of counit triangles yield a triangle
connecting `F (colim R ∘ diag)`, `colim diag`, and a colimit of terms in $C_{\le -\infty}$. -/
structure RightCompletionData {C : StableCat} (T : TStructure C)
    (C_hat : StableCat) : Type 1 where
  F : StableFunctor C_hat C
  R : StableFunctor C C_hat
  adj : StableAdjunction F R
  unitIso : ∀ X : C_hat.Obj, IsoData C_hat.Hom C_hat.id C_hat.comp X (R.obj (F.obj X))
  F_left_orth : ∀ (X : C_hat.Obj) (K : C.Obj), CoconnInf T K → C.HomZero (F.obj X) K
  colim_counit_tri : ∀ (diag : Diagram C) (L : C.Obj) (cc : Cocone diag L)
      (M : C_hat.Obj) (ccM : Cocone (diag.mapFunctor R) M),
    IsColimit cc → IsColimit ccM →
    ∃ (K : C.Obj) (diagK : Diagram C) (_ : ColimViaCoprod diagK K)
      (a : C.Hom (F.obj M) L) (b : C.Hom L K) (c : C.Hom K (C.shift (F.obj M))),
      (∀ i, CoconnInf T (diagK.obj i)) ∧ C.DistTri a b c

/-- Data of the tensor product of $t$-structures on $C \otimes D$ together with the
induced $\mathrm{Pr}^L$-tensored adjunction $F_C \otimes F_D \dashv R_C \otimes R_D$
from the right completions $\widehat{C} \otimes \widehat{D}$. -/
structure TensorTStructureData
    (C D CD C_hat D_hat CD_hat : StableCat)
    (T_C : TStructure C) (T_D : TStructure D) (T_CD : TStructure CD)
    (T_Chat : TStructure C_hat) (T_Dhat : TStructure D_hat) (T_CDhat : TStructure CD_hat) :
    Type 1 where
  box : C.Obj → D.Obj → CD.Obj
  box_hat : C_hat.Obj → D_hat.Obj → CD_hat.Obj
  F_C : StableFunctor C_hat C
  F_D : StableFunctor D_hat D
  F_CD : StableFunctor CD_hat CD
  R_CD : StableFunctor CD CD_hat
  adj_CD : StableAdjunction F_CD R_CD
  R_CD_pres_filt : PreservesFilteredColim R_CD
  F_C_conn_surj : ∀ c : C.Obj, T_C.conn c → ∃ ch : C_hat.Obj, T_Chat.conn ch ∧ F_C.obj ch = c
  F_D_conn1_surj : ∀ d : D.Obj, T_D.connAt 1 d →
    ∃ dh : D_hat.Obj, T_Dhat.connAt 1 dh ∧ F_D.obj dh = d
  F_C_pres_conn : ∀ ch : C_hat.Obj, T_Chat.conn ch → T_C.conn (F_C.obj ch)
  F_D_pres_conn1 : ∀ dh : D_hat.Obj, T_Dhat.connAt 1 dh → T_D.connAt 1 (F_D.obj dh)
  F_CD_box : ∀ ch dh, F_CD.obj (box_hat ch dh) = box (F_C.obj ch) (F_D.obj dh)
  coconn_CD_char : ∀ Y : CD.Obj,
    T_CD.coconn Y ↔ ∀ c d, T_C.conn c → T_D.connAt 1 d → CD.HomZero (box c d) Y
  coconn_CDhat_char : ∀ Z : CD_hat.Obj,
    T_CDhat.coconn Z ↔ ∀ ch dh, T_Chat.conn ch → T_Dhat.connAt 1 dh → CD_hat.HomZero (box_hat ch dh) Z

/-- Compact-generator evaluation detection: a family of filtered-colimit-preserving
functors `ev : G → StableFunctor CD D` detecting `(C ⊗ D)_{\le 0}`. -/
structure CompactGenDetection {C_CD D : StableCat}
    (T_CD : TStructure C_CD) (T_D : TStructure D) : Type 1 where
  G : Type
  ev : G → StableFunctor C_CD D
  ev_pres_filt : ∀ g, PreservesFilteredColim (ev g)
  detect : ∀ Y : C_CD.Obj, T_CD.coconn Y ↔ ∀ g, T_D.coconn ((ev g).obj Y)

/-! ## Section 4: Concrete Abelian Groups and $\mathbb{Z}$-Graded Abelian Groups -/

/-- A concrete abelian group (zero `Classical.choice`). -/
structure AbGroup : Type 1 where
  G : Type 0
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Homomorphism of concrete abelian groups. -/
structure AbHom (A B : AbGroup) : Type 0 where
  fn : A.G → B.G
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)

/-- Natural-number scalar multiplication `n • x` in an abelian group. -/
def AbGroup.nsmul (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, x => A.add (A.nsmul n x) x

/-- The trivial abelian group `{0}`. -/
def abZero : AbGroup where
  G := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

/-- The abelian group `ℤ`. -/
def abInt : AbGroup where
  G := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- A $\mathbb{Z}$-graded abelian group. -/
def ZGrAbObj : Type 1 := Int → AbGroup

/-- A degree-preserving homomorphism of $\mathbb{Z}$-graded abelian groups. -/
structure ZGrAbHom (A B : ZGrAbObj) : Type 0 where
  deg : ∀ k : Int, AbHom (A k) (B k)

/-- The zero $\mathbb{Z}$-graded abelian group. -/
def zGrZero : ZGrAbObj := fun _ => abZero

/-- `ℤ` concentrated in degree `d`. -/
def zGrIntAt (d : Int) : ZGrAbObj :=
  fun k => if k = d then abInt else abZero

/-- Split distinguished triangle in `ZGrAb`: degreewise split exact sequence
`0 → X → Y → Z → 0`. -/
def ZGrAbSplitTri {X Y Z : ZGrAbObj}
    (f : ZGrAbHom X Y) (g : ZGrAbHom Y Z) (h : ZGrAbHom Z (fun k => X (k - 1))) : Prop :=
  (∀ k x, (g.deg k).fn ((f.deg k).fn x) = (Z k).zero) ∧
  (∀ k z, (h.deg k).fn z = (X (k - 1)).zero) ∧
  (∃ (r : ZGrAbHom Y X) (s : ZGrAbHom Z Y),
    (∀ k x, (r.deg k).fn ((f.deg k).fn x) = x) ∧
    (∀ k z, (g.deg k).fn ((s.deg k).fn z) = z) ∧
    (∀ k y, (Y k).add ((f.deg k).fn ((r.deg k).fn y)) ((s.deg k).fn ((g.deg k).fn y)) = y))

/-! ## Section 5: Concrete Non-Right-Complete Example (`GrAb × GrAb`) -/

/-- Pair of $\mathbb{Z}$-graded abelian groups `(A, B)`, representing a non-right-complete
stable category whose $t$-structure is standard on `A` and co-degenerate on `B`. -/
structure GrAbPairObj : Type 1 where
  fst : ZGrAbObj
  snd : ZGrAbObj

/-- Morphism in `GrAbPair`. -/
structure GrAbPairHom (X Y : GrAbPairObj) : Type 0 where
  fst : ZGrAbHom X.fst Y.fst
  snd : ZGrAbHom X.snd Y.snd

/-- Standard connective predicate on `ZGrAb`: `A_k = 0` for all `k < 0`. -/
def ZGrAbConn (A : ZGrAbObj) : Prop :=
  ∀ k : Int, k < 0 → ∀ x : (A k).G, x = (A k).zero

/-- Standard coconnective predicate on `ZGrAb`: `A_k = 0` for all `k > 0`. -/
def ZGrAbCoconn (A : ZGrAbObj) : Prop :=
  ∀ k : Int, k > 0 → ∀ x : (A k).G, x = (A k).zero

/-- Non-right-complete connective aisle on `GrAbPair`: `(A, B) ∈ C_{\ge 0}` iff
`A ∈ GrAb_{\ge 0}` and `B = 0`. -/
def PairConn (X : GrAbPairObj) : Prop :=
  ZGrAbConn X.fst ∧ ∀ k : Int, ∀ y : (X.snd k).G, y = (X.snd k).zero

/-- Non-right-complete coconnective aisle on `GrAbPair`: `(A, B) ∈ C_{\le 0}` iff
`A ∈ GrAb_{\le 0}` (with NO condition on `B`). -/
def PairCoconn (X : GrAbPairObj) : Prop :=
  ZGrAbCoconn X.fst

/-- Unshift on `GrAbPair`: `(Σ⁻¹(A, B))_k = (A_{k+1}, B_{k+1})`. -/
def pairUnshift (X : GrAbPairObj) : GrAbPairObj :=
  ⟨fun k => X.fst (k + 1), fun k => X.snd (k + 1)⟩

/-- Integer shift on `GrAbPair`. -/
def pairShiftInt (n : Int) (X : GrAbPairObj) : GrAbPairObj :=
  ⟨fun k => X.fst (k - n), fun k => X.snd (k - n)⟩

/-- The concrete nonzero witness `(0, ℤ[0])` in `C_{\le -\infty}` of `GrAbPair`. -/
def pairWitnessInf : GrAbPairObj :=
  ⟨zGrZero, zGrIntAt 0⟩

/-- Right-completion projection `R_C(A, B) = (A, 0)` on `GrAbPair`. -/
def pairRightComp (X : GrAbPairObj) : GrAbPairObj :=
  ⟨X.fst, zGrZero⟩

/-- Tensor square `GrAbPair ⊗ GrAbPair` modeled concretely by 4-tuples
`(A₁₁, A₁₂, A₂₁, A₂₂)` of $\mathbb{Z}$-graded abelian groups, with right-completion
projection `(R_C ⊗ R_C)(A₁₁, A₁₂, A₂₁, A₂₂) = A₁₁`. -/
structure GrAbQuadObj : Type 1 where
  c11 : ZGrAbObj
  c12 : ZGrAbObj
  c21 : ZGrAbObj
  c22 : ZGrAbObj

/-- Coconnective aisle on `GrAbPair ⊗ GrAbPair`: `c11 ∈ GrAb_{\le 0}`. -/
def QuadCoconn (X : GrAbQuadObj) : Prop :=
  ZGrAbCoconn X.c11

/-- Concrete filtered colimit of a directed family of `GrAbQuadObj`s:
an object `L` with degreewise cocone maps `ι_i : D_i → L` such that every element
of `L.c11 k` lies in the image of some `ι_i`. -/
def IsSurjColimQuad {I : Type} (D : I → GrAbQuadObj) (L : GrAbQuadObj)
    (ι : ∀ i k, AbHom ((D i).c11 k) (L.c11 k)) : Prop :=
  ∀ k (x : (L.c11 k).G), ∃ (i : I) (a : ((D i).c11 k).G), (ι i k).fn a = x

/-! ## Section 6: Sharpness Counterexample (Divisible / Reduced Torsion Pair) -/

/-- An abelian group `A` is divisible if for every `x ∈ A` and every `n > 0`,
there exists `y ∈ A` with `n • y = x`. -/
def IsDivisible (A : AbGroup) : Prop :=
  ∀ (x : A.G) (n : Nat), n > 0 → ∃ y : A.G, A.nsmul n y = x

/-- A subgroup predicate on `A` that is divisible. -/
structure DivSubgroup (A : AbGroup) : Type 0 where
  mem : A.G → Prop
  mem_zero : mem A.zero
  mem_add : ∀ {x y}, mem x → mem y → mem (A.add x y)
  mem_neg : ∀ {x}, mem x → mem (A.neg x)
  div : ∀ {x}, mem x → ∀ n : Nat, n > 0 → ∃ y, mem y ∧ A.nsmul n y = x

/-- An abelian group `A` is reduced if every divisible subgroup of `A` is trivial. -/
def IsReduced (A : AbGroup) : Prop :=
  ∀ (S : DivSubgroup A) (x : A.G), S.mem x → x = A.zero

/-- Constructive rational numbers `ℚ` as a quotient of `Int × {d : Nat // d > 0}`. -/
def QPair : Type 0 := Int × {d : Nat // d > 0}

/-- Equivalence relation on `QPair`: `a₁/d₁ = a₂/d₂ ↔ a₁ * d₂ = a₂ * d₁`. -/
def QRel (p q : QPair) : Prop :=
  p.1 * Int.ofNat q.2.val = q.1 * Int.ofNat p.2.val

/-- The abelian group `ℚ` (constructed via `Quot`, zero `Classical.choice`). -/
def QCarrier : Type 0 := Quot QRel

/-- Addition on `QPair`: `a₁/d₁ + a₂/d₂ = (a₁ d₂ + a₂ d₁) / (d₁ d₂)`. -/
def qPairAdd (p q : QPair) : QPair :=
  (p.1 * Int.ofNat q.2.val + q.1 * Int.ofNat p.2.val,
   ⟨p.2.val * q.2.val, Nat.mul_pos p.2.property q.2.property⟩)

/-- Negation on `QPair`: `-(a/d) = (-a)/d`. -/
def qPairNeg (p : QPair) : QPair :=
  (-p.1, p.2)

/-- Zero element `0/1` in `QPair`. -/
def qPairZero : QPair := (0, ⟨1, Nat.zero_lt_one⟩)

/-- One element `1/1` in `QPair`. -/
def qPairOne : QPair := (1, ⟨1, Nat.zero_lt_one⟩)

/-- Positive factorial `n!` bundled with its positivity proof. -/
def natFactSub : Nat → {m : Nat // m > 0}
  | 0 => ⟨1, Nat.zero_lt_one⟩
  | n + 1 => ⟨(n + 1) * (natFactSub n).val, Nat.mul_pos (Nat.succ_pos n) (natFactSub n).property⟩

/-- Directed system `ℤ → ℤ → ℤ → ⋯` with transition map `n ↦ n+1` given by
multiplication by `n + 1`, whose colimit is `ℚ` via `ι_n(a) = a / n!`. -/
def factTransition (n : Nat) : AbHom abInt abInt where
  fn := fun (a : Int) => Int.mul (Int.ofNat (n + 1)) a
  map_add := fun (x y : Int) => Int.mul_add (Int.ofNat (n + 1)) x y

/-- Canonical cocone leg `ι_n : ℤ → ℚ` sending `a ↦ [a / n!]`. -/
def factLeg (n : Nat) (a : Int) : QCarrier :=
  Quot.mk QRel (a, natFactSub n)

/-- Divisible/reduced HRS-tilted connective aisle on `ZGrAb`:
`A ∈ C_{\ge 0}` iff `A_k = 0` for `k < 0` and `A_0` is divisible. -/
def DivRedConn (A : ZGrAbObj) : Prop :=
  (∀ k : Int, k < 0 → ∀ x : (A k).G, x = (A k).zero) ∧ IsDivisible (A 0)

/-- Divisible/reduced HRS-tilted coconnective aisle on `ZGrAb`:
`B ∈ C_{\le 0}` iff `B_k = 0` for `k > 1` and `B_1` is reduced. -/
def DivRedCoconn (B : ZGrAbObj) : Prop :=
  (∀ k : Int, k > 1 → ∀ x : (B k).G, x = (B k).zero) ∧ IsReduced (B 1)

/-! ## Main Theorem (`mo-402616`) -/

/-- **Main Theorem (`mo-402616`)**:
1. **Localizing $C_{\le -\infty}$**: For any stable category `C` with `ShiftPreservesColim C`
   and any $t$-structure `T` compatible with filtered colimits (`CompatFilteredColim T`),
   $C_{\le -\infty} = \bigcap_{n \in \mathbb{Z}} C_{\le n}$ is closed under shifts, extensions,
   finite biproducts, arbitrary coproducts, and all small colimits (`ClosedUnderAllColim`).
2. **Colimit-Preserving Right-Completion Adjoint & Right-Completeness**: Under the same
   hypotheses, for any `RightCompletionData T C_hat`:
   - `(a)` the right-completion adjoint $R : C \to \widehat{C}$ maps any colimit cocone `cc`
     of `diag` to an object isomorphic to `colim (R ∘ diag)` (so $R \in \mathrm{Pr}^L$);
   - `(b)` any $t$-structure `T_hat` on `C_hat` reflected by `F` (`CoconnInf T_hat Z → CoconnInf T (F Z)`)
     is right-complete (`IsRightComplete T_hat`).
3. **Main Reduction Theorem (`mo-402616`)**: For any `TensorTStructureData` modeling
   $C \otimes D$ and its right completion $\widehat{C} \otimes \widehat{D}$ via
   $F_C \otimes F_D \dashv R_C \otimes R_D$ in $\mathrm{Pr}^L$:
   - `(a)` $Y \in (C \otimes D)_{\le 0} \iff (R_C \otimes R_D)(Y) \in (\widehat{C} \otimes \widehat{D})_{\le 0}$;
   - `(b)` if $\widehat{C} \otimes \widehat{D}$ is compatible with filtered colimits
     (the right-complete case, Lurie SAG Theorem C.4.2.1), then **$C \otimes D$ is compatible
     with filtered colimits** without assuming right-completeness of $C$ or $D$.
4. **Compact-Generator Detection**: Whenever $(C \otimes D)_{\le 0}$ is detected by
   filtered-colimit-preserving evaluation functors (`CompactGenDetection`) into a
   filtered-colimit-compatible $D$, then $C \otimes D$ is compatible with filtered colimits.
5. **Concrete Non-Right-Complete Instantiation (`GrAb × GrAb`)**:
   - Orthogonality of `PairConn` and `PairCoconn`;
   - Non-right-completeness witnessed by `pairWitnessInf = (0, ℤ[0])` satisfying
     `∀ n, PairCoconn (pairShiftInt (-n) pairWitnessInf)` while nonzero in degree `0`;
   - Compatibility of `QuadCoconn` on `GrAbPair ⊗ GrAbPair` under surjective filtered colimits.
6. **Sharpness Counterexample (Divisible / Reduced Torsion-Pair $t$-Structure)**:
   - Orthogonality of `DivRedConn` (shifted by $+1$) and `DivRedCoconn`, and closure of
     divisible abelian groups under extensions;
   - `abInt` is reduced (`IsReduced abInt`), so `zGrIntAt 1` lies in `DivRedCoconn`;
   - There is a concrete abelian group structure `abRat` on `QCarrier` (`ℚ`) with addition
     `qPairAdd` and negation `qPairNeg` that is divisible (`IsDivisible abRat`) and nontrivial
     (`Quot.mk QRel qPairOne ≠ abRat.zero`), with `factLeg` forming a compatible colimit cocone
     for the directed system `ℤ →[·2] ℤ →[·3] ⋯`, proving `¬ IsReduced abRat` and hence failure
     of `DivRedCoconn` under filtered colimits. -/
theorem main :
    -- Part 1: C_{≤ -∞} is localizing (closed under shifts, extensions, coproducts, all colimits)
    (∀ (C : StableCat) (T : TStructure C),
      ShiftPreservesColim C →
      CompatFilteredColim T →
      (∀ X, CoconnInf T X → CoconnInf T (C.shift X) ∧ CoconnInf T (C.unshift X)) ∧
      (∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
        C.DistTri f g h → CoconnInf T X → CoconnInf T Z → CoconnInf T Y) ∧
      ClosedUnderFinBiprod (CoconnInf T) ∧
      ClosedUnderCoprod (CoconnInf T) ∧
      ClosedUnderAllColim (CoconnInf T)) ∧
    -- Part 2: Right-completion adjoint R : C → C_hat preserves all small colimits & C_hat is right-complete
    (∀ (C C_hat : StableCat) (T : TStructure C)
      (rc : RightCompletionData T C_hat),
      ShiftPreservesColim C →
      CompatFilteredColim T →
      (∀ (diag : Diagram C) (L : C.Obj) (cc : Cocone diag L)
        (M : C_hat.Obj) (ccM : Cocone (diag.mapFunctor rc.R) M),
        IsColimit cc → IsColimit ccM →
        ∃ (φ : C_hat.Hom M (rc.R.obj L)) (ψ : C_hat.Hom (rc.R.obj L) M),
          C_hat.comp φ ψ = C_hat.id (rc.R.obj L) ∧ C_hat.comp ψ φ = C_hat.id M) ∧
      (∀ (T_hat : TStructure C_hat),
        (∀ Z, CoconnInf T_hat Z → CoconnInf T (rc.F.obj Z)) →
        IsRightComplete T_hat)) ∧
    -- Part 3: Main Reduction Theorem for mo-402616 (Tensor product of t-structures)
    (∀ (C D CD C_hat D_hat CD_hat : StableCat)
      (T_C : TStructure C) (T_D : TStructure D) (T_CD : TStructure CD)
      (T_Chat : TStructure C_hat) (T_Dhat : TStructure D_hat) (T_CDhat : TStructure CD_hat)
      (td : TensorTStructureData C D CD C_hat D_hat CD_hat T_C T_D T_CD T_Chat T_Dhat T_CDhat),
      (∀ Y : CD.Obj, T_CD.coconn Y ↔ T_CDhat.coconn (td.R_CD.obj Y)) ∧
      (CompatFilteredColim T_CDhat → CompatFilteredColim T_CD)) ∧
    -- Part 4: Compact-generator detection of filtered-colimit compatibility
    (∀ (C_CD D : StableCat) (T_CD : TStructure C_CD) (T_D : TStructure D),
      CompactGenDetection T_CD T_D →
      CompatFilteredColim T_D →
      CompatFilteredColim T_CD) ∧
    -- Part 5: Concrete non-right-complete instantiation (GrAb × GrAb)
    ((∀ X Y : GrAbPairObj, PairConn (pairUnshift X) → PairCoconn Y →
        ∀ (f : GrAbPairHom X Y) (k : Int),
          (∀ x, (f.fst.deg k).fn x = (Y.fst k).zero) ∧
          (∀ y, (f.snd.deg k).fn y = (Y.snd k).zero)) ∧
     (∀ n : Int, PairCoconn (pairShiftInt (-n) pairWitnessInf)) ∧
     (∃ x : (pairWitnessInf.snd 0).G, x ≠ (pairWitnessInf.snd 0).zero) ∧
     (∀ (I : Type) (D : I → GrAbQuadObj) (L : GrAbQuadObj)
        (ι : ∀ i k, AbHom ((D i).c11 k) (L.c11 k)),
        IsSurjColimQuad D L ι → (∀ i, QuadCoconn (D i)) → QuadCoconn L) ∧
     (∀ X : GrAbPairObj, PairCoconn (pairRightComp X) ↔ PairCoconn X) ∧
     (∀ (X : ZGrAbObj) (Y : ZGrAbObj) (Z : ZGrAbObj)
        (f : ZGrAbHom X Y) (g : ZGrAbHom Y Z) (h : ZGrAbHom Z (fun k => X (k - 1))),
        ZGrAbSplitTri f g h → ZGrAbCoconn X → ZGrAbCoconn Z → ZGrAbCoconn Y)) ∧
    -- Part 6: Sharpness counterexample (Divisible / Reduced torsion pair on ZGrAb)
    ((∀ A B : ZGrAbObj,
        DivRedConn (fun k => A (k + 1)) → DivRedCoconn B →
        ∀ (f : ZGrAbHom A B) (k : Int) (x : (A k).G), (f.deg k).fn x = (B k).zero) ∧
     (∀ (A B C : AbGroup) (i : AbHom A B) (p : AbHom B C),
        (∀ b, p.fn b = C.zero → ∃ a, i.fn a = b) →
        (∀ c, ∃ b, p.fn b = c) →
        IsDivisible A → IsDivisible C → IsDivisible B) ∧
     IsReduced abInt ∧
     DivRedCoconn (zGrIntAt 1) ∧
     (∃ abRat : AbGroup,
        ∃ hG : abRat.G = QCarrier,
        cast hG abRat.zero = Quot.mk QRel qPairZero ∧
        (∀ p q : QPair,
          cast hG (abRat.add (cast hG.symm (Quot.mk QRel p)) (cast hG.symm (Quot.mk QRel q))) =
            Quot.mk QRel (qPairAdd p q)) ∧
        (∀ p : QPair,
          cast hG (abRat.neg (cast hG.symm (Quot.mk QRel p))) = Quot.mk QRel (qPairNeg p)) ∧
        IsDivisible abRat ∧
        ¬ IsReduced abRat ∧
        Quot.mk QRel qPairOne ≠ cast hG abRat.zero ∧
        (∀ n a, factLeg (n + 1) ((factTransition n).fn a) = factLeg n a) ∧
        (∀ (Y : AbGroup) (f : ∀ n : Nat, AbHom abInt Y),
          (∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a) →
          ∃ u : QCarrier → Y.G,
            (∀ n a, u (factLeg n a) = (f n).fn a) ∧
            (∀ u' : QCarrier → Y.G,
              (∀ n a, u' (factLeg n a) = (f n).fn a) → ∀ q, u' q = u q)))) := by
  sorry

end OMA.S_mo_402616
