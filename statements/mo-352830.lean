import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 352830: Characterizing the Left / Right Classes of (Weak) Factorization Systems

Formalization of the structural characterization of left and right classes of orthogonal
factorization systems (OFS) and weak factorization systems (WFS) in a category $\mathcal{C}$:

1. **Universal Closure Laws of Right & Left Lifting Classes (WFS & OFS)**:
   - For any class of morphisms $S$, the right weak lifting class $S^\pitchfork$ (and right
     orthogonal class $S^\perp$) is closed under isomorphisms, composition, retracts in
     $\mathcal{C}^{[1]}$, and pullbacks (base-change).
   - Dually, for any class $T$, the left weak lifting class ${}^\pitchfork T$ (and left
     orthogonal class ${}^\perp T$) is closed under isomorphisms, composition, retracts in
     $\mathcal{C}^{[1]}$, and pushouts (cobase-change).

2. **Non-Dual Reflective Arrow-Category Criterion for OFS Right Classes**:
   If a class $\mathcal{M} \subseteq \mathrm{Mor}(\mathcal{C})$ is closed under isomorphisms,
   composition, and pullbacks, and every morphism $f : X \to Y$ admits a codomain-fixing
   reflection $(l_f, \mathrm{id}_Y) : f \to r_f$ into $\mathcal{M}$ in $\mathcal{C}^{[1]}$,
   then every reflection leg $l_f$ is left orthogonal to $\mathcal{M}$ ($l_f \perp \mathcal{M}$)
   and $({}^\perp \mathcal{M}, \mathcal{M})$ forms an Orthogonal Factorization System on $\mathcal{C}$.

3. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* On the 3-object poset category `0 ≤ 1 ≤ 2`, a strictly non-trivial
     Orthogonal Factorization System $(L, R)$ where $(0 \le 1) \in L \setminus R$,
     $(1 \le 2) \in R \setminus L$, and $(0 \le 2) \notin L \cup R$.
   - *(Negative)* On the same category, a class $\mathcal{M}_{\mathrm{bad}}$ containing all
     isomorphisms that fails composition closure and therefore cannot be the right class
     of any WFS or OFS.
-/

namespace OMA.S_mo_352830

/-- Minimal small category structure. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A class of morphisms in a category `C`. -/
abbrev MorClass (C : SmallCat) := ∀ {X Y : C.Obj}, C.Hom X Y → Prop

/-- Isomorphism predicate on a morphism `f : X → Y`. -/
def IsIso {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Weak lifting property `l ⋔ r`: every commutative square `r ∘ u = v ∘ l` admits a filler `d`. -/
def HasLift {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y),
    C.comp r u = C.comp v l →
    ∃ d : C.Hom B X, C.comp d l = u ∧ C.comp r d = v

/-- Orthogonal lifting property `l ⊥ r`: every commutative square `r ∘ u = v ∘ l` admits a
    **unique** diagonal filler `d`. -/
def IsOrth {C : SmallCat} {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y),
    C.comp r u = C.comp v l →
    ∃ d : C.Hom B X,
      (C.comp d l = u ∧ C.comp r d = v) ∧
      ∀ d' : C.Hom B X, C.comp d' l = u → C.comp r d' = v → d' = d

/-- Right weak lifting class `S^⋔`. -/
def RLP {C : SmallCat} (S : MorClass C) : MorClass C :=
  fun {_ _} r => ∀ {A B : C.Obj} (l : C.Hom A B), S l → HasLift l r

/-- Left weak lifting class `^⋔ T`. -/
def LLP {C : SmallCat} (T : MorClass C) : MorClass C :=
  fun {_ _} l => ∀ {X Y : C.Obj} (r : C.Hom X Y), T r → HasLift l r

/-- Right orthogonal class `S^⊥`. -/
def ROrth {C : SmallCat} (S : MorClass C) : MorClass C :=
  fun {_ _} r => ∀ {A B : C.Obj} (l : C.Hom A B), S l → IsOrth l r

/-- Left orthogonal class `^⊥ T`. -/
def LOrth {C : SmallCat} (T : MorClass C) : MorClass C :=
  fun {_ _} l => ∀ {X Y : C.Obj} (r : C.Hom X Y), T r → IsOrth l r

/-- `f` is a retract of `g` in the arrow category `C^{[1]}`. -/
def IsArrowRetract {C : SmallCat} {A B X Y : C.Obj}
    (f : C.Hom A B) (g : C.Hom X Y) : Prop :=
  ∃ (i1 : C.Hom A X) (r1 : C.Hom X A) (i2 : C.Hom B Y) (r2 : C.Hom Y B),
    C.comp r1 i1 = C.id A ∧
    C.comp r2 i2 = C.id B ∧
    C.comp g i1 = C.comp i2 f ∧
    C.comp f r1 = C.comp r2 g

/-- Pullback square predicate: `p1 : P → X`, `p2 : P → Z` is a pullback of `r : X → Y`
    along `g : Z → Y`. -/
def IsPullbackSq {C : SmallCat} {P X Y Z : C.Obj}
    (p1 : C.Hom P X) (p2 : C.Hom P Z) (r : C.Hom X Y) (g : C.Hom Z Y) : Prop :=
  C.comp r p1 = C.comp g p2 ∧
  ∀ {W : C.Obj} (h1 : C.Hom W X) (h2 : C.Hom W Z),
    C.comp r h1 = C.comp g h2 →
    ∃ k : C.Hom W P,
      (C.comp p1 k = h1 ∧ C.comp p2 k = h2) ∧
      ∀ k' : C.Hom W P, C.comp p1 k' = h1 → C.comp p2 k' = h2 → k' = k

/-- Pushout square predicate: `q1 : Y → Q`, `q2 : Z → Q` is a pushout of `l : X → Y`
    along `g : X → Z`. -/
def IsPushoutSq {C : SmallCat} {X Y Z Q : C.Obj}
    (l : C.Hom X Y) (g : C.Hom X Z) (q1 : C.Hom Y Q) (q2 : C.Hom Z Q) : Prop :=
  C.comp q1 l = C.comp q2 g ∧
  ∀ {W : C.Obj} (h1 : C.Hom Y W) (h2 : C.Hom Z W),
    C.comp h1 l = C.comp h2 g →
    ∃ k : C.Hom Q W,
      (C.comp k q1 = h1 ∧ C.comp k q2 = h2) ∧
      ∀ k' : C.Hom Q W, C.comp k' q1 = h1 → C.comp k' q2 = h2 → k' = k

/-- Closure axioms for a right class of a WFS/OFS: isomorphisms, composition, retracts,
    and base-change (pullbacks). -/
def RightClosed {C : SmallCat} (M : MorClass C) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → M f) ∧
  (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), M g → M f → M (C.comp g f)) ∧
  (∀ {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y), IsArrowRetract f g → M g → M f) ∧
  (∀ {P X Y Z : C.Obj} (p1 : C.Hom P X) (p2 : C.Hom P Z) (r : C.Hom X Y) (g : C.Hom Z Y),
    IsPullbackSq p1 p2 r g → M r → M p2)

/-- Closure axioms for a left class of a WFS/OFS: isomorphisms, composition, retracts,
    and cobase-change (pushouts). -/
def LeftClosed {C : SmallCat} (M : MorClass C) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → M f) ∧
  (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), M g → M f → M (C.comp g f)) ∧
  (∀ {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y), IsArrowRetract f g → M g → M f) ∧
  (∀ {X Y Z Q : C.Obj} (l : C.Hom X Y) (g : C.Hom X Z) (q1 : C.Hom Y Q) (q2 : C.Hom Z Q),
    IsPushoutSq l g q1 q2 → M l → M q2)

/-- Weak Factorization System `(L, R)` on `C`. -/
def IsWFS {C : SmallCat} (L R : MorClass C) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), L l ∧ R r ∧ C.comp r l = f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), L f ↔ LLP R f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), R f ↔ RLP L f)

/-- Orthogonal Factorization System `(L, R)` on `C`. -/
def IsOFS {C : SmallCat} (L R : MorClass C) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), L l ∧ R r ∧ C.comp r l = f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), L f ↔ LOrth R f) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), R f ↔ ROrth L f)

/-- Codomain-fixing reflection of `f : X → Y` into `M` in the arrow category `C^{[1]}`:
    a factorization `f = r ∘ l` with `r ∈ M` such that `(l, id_Y) : f → r` is universal
    among arrow-category morphisms from `f` to any `m ∈ M` with the same codomain `Y`. -/
def IsCodomainReflection {C : SmallCat} (M : MorClass C)
    {X Y E : C.Obj} (f : C.Hom X Y) (l : C.Hom X E) (r : C.Hom E Y) : Prop :=
  M r ∧ C.comp r l = f ∧
  ∀ {A : C.Obj} (m : C.Hom A Y) (u : C.Hom X A),
    M m → C.comp m u = f →
    ∃ h : C.Hom E A,
      (C.comp h l = u ∧ C.comp m h = r) ∧
      ∀ h' : C.Hom E A, C.comp h' l = u → C.comp m h' = r → h' = h

/-- Category `C` has pullbacks of morphisms in `M` along arbitrary morphisms. -/
def HasMPullbacks {C : SmallCat} (M : MorClass C) : Prop :=
  ∀ {X Y Z : C.Obj} (r : C.Hom X Y) (g : C.Hom Z Y),
    M r → ∃ (P : C.Obj) (p1 : C.Hom P X) (p2 : C.Hom P Z), IsPullbackSq p1 p2 r g

/--
Main theorem for MathOverflow 352830 (Characterizing left/right classes of OFS and WFS):

1. **Universal Closure Laws**:
   For every small category `C` and morphism class `S`:
   - `RightClosed (RLP S)` and `RightClosed (ROrth S)` (isomorphisms, composition, arrow
     retracts, and pullbacks);
   - `LeftClosed (LLP S)` and `LeftClosed (LOrth S)` (isomorphisms, composition, arrow
     retracts, and pushouts).

2. **Non-Dual Reflective Arrow-Category Criterion for OFS Right Classes**:
   If `M` is `RightClosed`, `C` has pullbacks of `M`-morphisms (`HasMPullbacks M`), and
   every morphism `f : X → Y` admits a codomain-fixing reflection `(l_f, id_Y) : f → r_f`
   into `M` (`IsCodomainReflection M f l_f r_f`), then `(LOrth M, M)` is an Orthogonal
   Factorization System on `C` (`IsOFS (LOrth M) M`).

3. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* There exist a small category `C`, two classes `L, R : MorClass C`,
     and three morphisms `fL, fR, fMid` such that `IsOFS L R`, `IsWFS L R`,
     `L fL ∧ ¬ R fL`, `R fR ∧ ¬ L fR`, and `¬ L fMid ∧ ¬ R fMid`.
   - *(Negative)* On a small category `C`, there exists a class `M_bad : MorClass C`
     containing all isomorphisms for which there is **no** class `L` making `IsWFS L M_bad`
     (nor `IsOFS L M_bad`).
-/
theorem main :
    (∀ (C : SmallCat) (S : MorClass C),
      RightClosed (RLP S) ∧ RightClosed (ROrth S) ∧
      LeftClosed (LLP S) ∧ LeftClosed (LOrth S)) ∧
    (∀ (C : SmallCat) (M : MorClass C),
      RightClosed M →
      HasMPullbacks M →
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), IsCodomainReflection M f l r) →
      IsOFS (LOrth M) M) ∧
    ((∃ (C : SmallCat) (L R : MorClass C)
        (X1 Y1 X2 Y2 X3 Y3 : C.Obj)
        (fL : C.Hom X1 Y1) (fR : C.Hom X2 Y2) (fMid : C.Hom X3 Y3),
      IsOFS L R ∧ IsWFS L R ∧
      (L fL ∧ ¬ R fL) ∧ (R fR ∧ ¬ L fR) ∧ (¬ L fMid ∧ ¬ R fMid)) ∧
     (∃ (C : SmallCat) (M_bad : MorClass C),
      (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → M_bad f) ∧
      (∀ L : MorClass C, ¬ IsWFS L M_bad) ∧
      (∀ L : MorClass C, ¬ IsOFS L M_bad))) := by
  sorry

end OMA.S_mo_352830
