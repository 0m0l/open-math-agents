import Mathlib.Init

/-!
# When Is the Category of Connective Objects a Topos? (MO 421860)

For a stable $\infty$-category (or triangulated/pointed category with suspension
autoequivalence) $\mathcal{C}$ equipped with a $t$-structure
$(\mathcal{C}_{\ge 0}, \mathcal{C}_{\le 0})$, the question asks when the full
subcategory $\mathcal{C}_{\ge 0}$ of connective objects is a topos (as motivated
by the analogy between Postnikov truncation in $\operatorname{Sp}_{\ge 0}$ and
truncation in an $\infty$-topos), and what structure arises when the $t$-structure
is compatible with sequential colimits.

We formalize the complete answer from first principles:
1. **Exact Topos Characterization (Negative / Collapse Theorem)**:
   For any pointed category $\mathcal{C}$ with a shift autoequivalence $S$
   and $t$-structure $T = (\mathcal{C}_{\ge 0}, \mathcal{C}_{\le 0})$, the
   connective subcategory $\mathcal{C}_{\ge 0}$ is pointed, and therefore:
   - $\mathcal{C}_{\ge 0}$ has a universal initial object (the Giraud / $\infty$-topos
     universality-of-colimits axiom) if and only if $\mathcal{C}_{\ge 0}$ is trivial
     (equivalent to the terminal category $*$).
   - $\mathcal{C}_{\ge 0}$ has a strict initial object if and only if
     $\mathcal{C}_{\ge 0}$ is trivial.
   - $\mathcal{C}_{\ge 0}$ is Cartesian closed (with its initial object, as in an
     elementary 1-topos) if and only if $\mathcal{C}_{\ge 0}$ is trivial.
2. **Prestable Structure and Compatibility with Sequential Colimits**:
   - The suspension $S$ restricts to a fully faithful endofunctor on
     $\mathcal{C}_{\ge 0}$ (the prestable property).
   - Connective objects $\mathcal{C}_{\ge 0}$ are automatically closed under
     sequential colimits in $\mathcal{C}$.
   - If the $t$-structure is compatible with sequential colimits ($\mathcal{C}_{\le 0}$
     is closed under sequential colimits), then the truncation functor $\tau_{\le -1}$
     (and hence $\tau_{\le 0}$) preserves sequential colimits.
3. **Concrete Nontrivial Grothendieck Prestable Witness**:
   There exists a nontrivial pointed category $\mathcal{C}$ with shift autoequivalence
   $S$ and $t$-structure $T$ (realized by $\mathbb{Z}$-graded $\mathbb{F}_2$-vector
   spaces, i.e., $D(\mathbb{F}_2)$ with its Postnikov $t$-structure) whose connective
   subcategory $\mathcal{C}_{\ge 0}$ is nontrivial and hence NOT a topos (failing
   universal initial object, strict initial object, and Cartesian closedness), while
   $\mathcal{C}$ has all sequential colimits, $T$ is compatible with sequential
   colimits, and sequential colimits in $\mathcal{C}_{\ge 0}$ preserve pullbacks
   (Lurie's Grothendieck prestable axiom).
-/

namespace OMA.S_mo_421860

/-- A locally small category. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A morphism `f : X → Y` is an isomorphism if it has a two-sided inverse. -/
def IsIso {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- An explicit isomorphism between two objects in `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- `I` is an initial object of `C`. -/
def IsInitial (C : Cat) (I : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ f : C.Hom I X, ∀ g : C.Hom I X, g = f

/-- `T` is a terminal object of `C`. -/
def IsTerminal (C : Cat) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ f : C.Hom X T, ∀ g : C.Hom X T, g = f

/-- `Z` is a zero object (both initial and terminal). -/
def IsZero (C : Cat) (Z : C.Obj) : Prop :=
  IsInitial C Z ∧ IsTerminal C Z

/-- `C` is pointed if it has a zero object. -/
def IsPointed (C : Cat) : Prop :=
  ∃ Z : C.Obj, IsZero C Z

/-- `C` is trivial (equivalent to the terminal category `*`): inhabited, with a
    unique morphism (necessarily an isomorphism) between any two objects. -/
def IsTrivialCat (C : Cat) : Prop :=
  (∃ _ : C.Obj, True) ∧
  ∀ X Y : C.Obj, ∃ f : C.Hom X Y, IsIso f ∧ ∀ g : C.Hom X Y, g = f

/-- `(P, p₁, p₂)` is a pullback of `f : X → Z` along `g : Y → Z`. -/
def IsPullback {C : Cat} {P X Y Z : C.Obj}
    (p₁ : C.Hom P X) (p₂ : C.Hom P Y) (f : C.Hom X Z) (g : C.Hom Y Z) : Prop :=
  C.comp f p₁ = C.comp g p₂ ∧
  ∀ (W : C.Obj) (u : C.Hom W X) (v : C.Hom W Y),
    C.comp f u = C.comp g v →
    ∃ h : C.Hom W P,
      C.comp p₁ h = u ∧ C.comp p₂ h = v ∧
      ∀ h' : C.Hom W P, C.comp p₁ h' = u → C.comp p₂ h' = v → h' = h

/-- `C` has a strict initial object: an initial object `I` such that every
    morphism `X → I` is an isomorphism. -/
def HasStrictInitial (C : Cat) : Prop :=
  ∃ I : C.Obj, IsInitial C I ∧ ∀ (X : C.Obj) (f : C.Hom X I), IsIso f

/-- `C` has a universal initial object (the Giraud / $\infty$-topos axiom that
    the empty colimit is preserved by pullbacks). -/
def HasUniversalInitial (C : Cat) : Prop :=
  ∃ I : C.Obj, IsInitial C I ∧
    ∀ (X Y P : C.Obj) (f : C.Hom X Y) (g : C.Hom I Y)
      (p₁ : C.Hom P X) (p₂ : C.Hom P I),
      IsPullback p₁ p₂ f g → IsInitial C P

/-- `(P, π₁, π₂)` is a binary product of `X` and `Y`. -/
def IsBinaryProduct {C : Cat} {P X Y : C.Obj}
    (π₁ : C.Hom P X) (π₂ : C.Hom P Y) : Prop :=
  ∀ (W : C.Obj) (u : C.Hom W X) (v : C.Hom W Y),
    ∃ h : C.Hom W P,
      C.comp π₁ h = u ∧ C.comp π₂ h = v ∧
      ∀ h' : C.Hom W P, C.comp π₁ h' = u → C.comp π₂ h' = v → h' = h

/-- `C` is Cartesian closed (with binary products and exponentials `Y^X`
    satisfying the universal evaluation property). -/
def IsCartesianClosed (C : Cat) : Prop :=
  (∀ X Y : C.Obj, ∃ (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y),
    IsBinaryProduct π₁ π₂) ∧
  (∀ (X Y : C.Obj), ∃ (E : C.Obj) (EX : C.Obj)
      (π₁ : C.Hom EX E) (π₂ : C.Hom EX X) (ev : C.Hom EX Y),
      IsBinaryProduct π₁ π₂ ∧
      ∀ (A AX : C.Obj) (q₁ : C.Hom AX A) (q₂ : C.Hom AX X) (f : C.Hom AX Y),
        IsBinaryProduct q₁ q₂ →
        ∃ g : C.Hom A E,
          (∀ (pair : C.Hom AX EX),
            C.comp π₁ pair = C.comp g q₁ → C.comp π₂ pair = q₂ →
            C.comp ev pair = f) ∧
          ∀ g' : C.Hom A E,
            (∀ (pair : C.Hom AX EX),
              C.comp π₁ pair = C.comp g' q₁ → C.comp π₂ pair = q₂ →
              C.comp ev pair = f) →
            g' = g)

/-- A pointed category with a distinguished zero object and canonical zero morphisms. -/
structure PointedCat extends Cat where
  zero : Obj
  toZero : ∀ X : Obj, Hom X zero
  fromZero : ∀ X : Obj, Hom zero X
  toZero_uniq : ∀ {X : Obj} (f : Hom X zero), f = toZero X
  fromZero_uniq : ∀ {X : Obj} (f : Hom zero X), f = fromZero X

/-- The canonical zero morphism `X → 0 → Y` in a pointed category. -/
def PointedCat.zeroMor (C : PointedCat) (X Y : C.Obj) : C.Hom X Y :=
  C.comp (C.fromZero Y) (C.toZero X)

/-- An autoequivalence `(F, G)` of a category `C` (modeling suspension $\Sigma$
    and loop $\Omega$ in a stable/triangulated category). -/
structure AutoEquiv (C : Cat) where
  F : C.Obj → C.Obj
  mapF : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (F X) (F Y)
  mapF_id : ∀ X : C.Obj, mapF (C.id X) = C.id (F X)
  mapF_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    mapF (C.comp g f) = C.comp (mapF g) (mapF f)
  G : C.Obj → C.Obj
  mapG : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (G X) (G Y)
  mapG_id : ∀ X : C.Obj, mapG (C.id X) = C.id (G X)
  mapG_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    mapG (C.comp g f) = C.comp (mapG g) (mapG f)
  unit : ∀ X : C.Obj, Iso C X (G (F X))
  unit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (unit Y).hom f = C.comp (mapG (mapF f)) (unit X).hom
  counit : ∀ X : C.Obj, Iso C (F (G X)) X
  counit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (counit X).hom = C.comp (counit Y).hom (mapF (mapG f))

/-- A $t$-structure $(\mathcal{C}_{\ge 0}, \mathcal{C}_{\le 0})$ on a pointed
    category `C` equipped with a shift autoequivalence `S` (homological
    convention: $S(\mathcal{C}_{\ge 0}) \subseteq \mathcal{C}_{\ge 0}$,
    $S^{-1}(\mathcal{C}_{\le 0}) \subseteq \mathcal{C}_{\le 0}$,
    $\operatorname{Hom}(\mathcal{C}_{\ge 0}, S^{-1}(\mathcal{C}_{\le 0})) = 0$,
    and every object admits a truncation decomposition
    $\tau_{\ge 0} X \to X \to \tau_{\le -1} X$). -/
structure TStructure (C : PointedCat) (S : AutoEquiv C.toCat) where
  isConn : C.Obj → Prop
  isTrunc : C.Obj → Prop
  zero_conn : isConn C.zero
  zero_trunc : isTrunc C.zero
  conn_iso : ∀ {X Y : C.Obj}, Iso C.toCat X Y → isConn X → isConn Y
  trunc_iso : ∀ {X Y : C.Obj}, Iso C.toCat X Y → isTrunc X → isTrunc Y
  susp_conn : ∀ X : C.Obj, isConn X → isConn (S.F X)
  loop_trunc : ∀ Y : C.Obj, isTrunc Y → isTrunc (S.G Y)
  orthog : ∀ (X Y : C.Obj), isConn X → isTrunc Y →
    ∀ f : C.Hom X (S.G Y), f = C.zeroMor X (S.G Y)
  trunc_decomp : ∀ X : C.Obj,
    ∃ (A B : C.Obj) (i : C.Hom A X) (p : C.Hom X (S.G B)),
      isConn A ∧ isTrunc B ∧
      C.comp p i = C.zeroMor A (S.G B) ∧
      (∀ (W : C.Obj), isConn W → ∀ f : C.Hom W X,
        ∃ g : C.Hom W A, C.comp i g = f ∧ ∀ g', C.comp i g' = f → g' = g) ∧
      (∀ (Z : C.Obj), isTrunc Z → ∀ f : C.Hom X (S.G Z),
        ∃ h : C.Hom (S.G B) (S.G Z),
          C.comp h p = f ∧ ∀ h', C.comp h' p = f → h' = h) ∧
      (IsZero C.toCat (S.G B) → IsIso i)

/-- The full subcategory $\mathcal{C}_{\ge 0}$ of connective objects of a $t$-structure. -/
def ConnectiveCat {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) : Cat where
  Obj := { X : C.Obj // T.isConn X }
  Hom := fun X Y => C.Hom X.1 Y.1
  id := fun X => C.id X.1
  comp := fun g f => C.comp g f
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f
  comp_assoc := fun h g f => C.comp_assoc h g f

/-- A sequential diagram $X_0 \to X_1 \to X_2 \to \cdots$ in `C`. -/
structure SeqDiag (C : Cat) where
  obj : Nat → C.Obj
  step : ∀ n : Nat, C.Hom (obj n) (obj (n + 1))

/-- A cocone over a sequential diagram `D` with apex `L`. -/
structure SeqCocone {C : Cat} (D : SeqDiag C) (L : C.Obj) where
  leg : ∀ n : Nat, C.Hom (D.obj n) L
  comm : ∀ n : Nat, C.comp (leg (n + 1)) (D.step n) = leg n

/-- `c` is a colimit cocone of the sequential diagram `D`. -/
def IsSeqColimit {C : Cat} {D : SeqDiag C} {L : C.Obj}
    (c : SeqCocone D L) : Prop :=
  ∀ (M : C.Obj) (d : SeqCocone D M),
    ∃ u : C.Hom L M,
      (∀ n : Nat, C.comp u (c.leg n) = d.leg n) ∧
      ∀ u' : C.Hom L M, (∀ n : Nat, C.comp u' (c.leg n) = d.leg n) → u' = u

/-- `C` has all sequential colimits. -/
def HasSeqColimits (C : Cat) : Prop :=
  ∀ D : SeqDiag C, ∃ (L : C.Obj) (c : SeqCocone D L), IsSeqColimit c

/-- A morphism (natural transformation) between sequential diagrams. -/
structure SeqNat {C : Cat} (D₁ D₂ : SeqDiag C) where
  comp : ∀ n : Nat, C.Hom (D₁.obj n) (D₂.obj n)
  nat : ∀ n : Nat, C.comp (D₂.step n) (comp n) = C.comp (comp (n + 1)) (D₁.step n)

/-- A $t$-structure is compatible with sequential colimits if $\mathcal{C}_{\le 0}$
    is closed under sequential colimits. -/
def SeqColimitCompatible {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) : Prop :=
  ∀ (D : SeqDiag C.toCat) (L : C.Obj) (c : SeqCocone D L),
    (∀ n : Nat, T.isTrunc (D.obj n)) → IsSeqColimit c → T.isTrunc L

/-- Sequential colimits in `C` preserve pullbacks (left-exactness of sequential
    colimits, the defining property of a Grothendieck prestable category). -/
def SeqColimitsPreservePullbacks (C : Cat) : Prop :=
  ∀ (DP DX DY DZ : SeqDiag C)
    (p₁ : SeqNat DP DX) (p₂ : SeqNat DP DY)
    (f : SeqNat DX DZ) (g : SeqNat DY DZ),
    (∀ n : Nat, IsPullback (p₁.comp n) (p₂.comp n) (f.comp n) (g.comp n)) →
    ∀ (LP LX LY LZ : C.Obj)
      (cP : SeqCocone DP LP) (cX : SeqCocone DX LX)
      (cY : SeqCocone DY LY) (cZ : SeqCocone DZ LZ),
      IsSeqColimit cP → IsSeqColimit cX → IsSeqColimit cY → IsSeqColimit cZ →
      ∀ (p₁L : C.Hom LP LX) (p₂L : C.Hom LP LY)
        (fL : C.Hom LX LZ) (gL : C.Hom LY LZ),
        (∀ n : Nat, C.comp p₁L (cP.leg n) = C.comp (cX.leg n) (p₁.comp n)) →
        (∀ n : Nat, C.comp p₂L (cP.leg n) = C.comp (cY.leg n) (p₂.comp n)) →
        (∀ n : Nat, C.comp fL (cX.leg n) = C.comp (cZ.leg n) (f.comp n)) →
        (∀ n : Nat, C.comp gL (cY.leg n) = C.comp (cZ.leg n) (g.comp n)) →
        IsPullback p₁L p₂L fL gL

/-- `p : X → Y` is a $\tau_{\le -1}$-truncation of `X` (i.e., `Y ≅ S.G B` with
    `isTrunc B` and `p` is initial among maps from `X` to $S^{-1}(\mathcal{C}_{\le 0})$). -/
def IsTruncM1 {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) (X Y : C.Obj) (p : C.Hom X Y) : Prop :=
  (∃ B : C.Obj, T.isTrunc B ∧ Nonempty (Iso C.toCat Y (S.G B))) ∧
  ∀ (Z : C.Obj), T.isTrunc Z → ∀ f : C.Hom X (S.G Z),
    ∃ h : C.Hom Y (S.G Z),
      C.comp h p = f ∧ ∀ h' : C.Hom Y (S.G Z), C.comp h' p = f → h' = h

/--
**Main Theorem (MO 421860 — When is the category of connective objects a topos?)**

1. **Topos Collapse Characterization**: For every pointed category `C` with
   autoequivalence `S` and $t$-structure `T`, the connective subcategory
   $\mathcal{C}_{\ge 0}$ is pointed, and:
   - $\mathcal{C}_{\ge 0}$ has a universal initial object iff $\mathcal{C}_{\ge 0}$ is trivial;
   - $\mathcal{C}_{\ge 0}$ has a strict initial object iff $\mathcal{C}_{\ge 0}$ is trivial;
   - $\mathcal{C}_{\ge 0}$ is Cartesian closed iff $\mathcal{C}_{\ge 0}$ is trivial.
2. **Prestable Structure & Sequential Colimits**:
   - The suspension `S` restricts to a fully faithful endofunctor on $\mathcal{C}_{\ge 0}$.
   - Connective objects $\mathcal{C}_{\ge 0}$ are closed under sequential colimits in `C`.
   - If `T` is compatible with sequential colimits ($\mathcal{C}_{\le 0}$ is closed under
     sequential colimits), then $\tau_{\le -1}$-truncation preserves sequential colimits.
3. **Concrete Nontrivial Grothendieck Prestable Witness**:
   There exists a pointed category `C` with shift autoequivalence `S` and $t$-structure `T`
   whose connective subcategory $\mathcal{C}_{\ge 0}$ is nontrivial — hence NOT a topos
   (failing universal initial object, strict initial object, and Cartesian closedness) —
   while `C` has all sequential colimits, `T` is compatible with sequential colimits,
   and sequential colimits in $\mathcal{C}_{\ge 0}$ preserve pullbacks.
-/
theorem main :
    (∀ (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S),
      IsPointed (ConnectiveCat T) ∧
      (HasUniversalInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
      (HasStrictInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
      (IsCartesianClosed (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T))) ∧
    (∀ (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S),
      (∀ (X Y : (ConnectiveCat T).Obj),
        (∀ f g : C.Hom X.1 Y.1, S.mapF f = S.mapF g → f = g) ∧
        (∀ h : C.Hom (S.F X.1) (S.F Y.1), ∃ f : C.Hom X.1 Y.1, S.mapF f = h)) ∧
      (∀ (D : SeqDiag C.toCat) (L : C.Obj) (c : SeqCocone D L),
        (∀ n : Nat, T.isConn (D.obj n)) → IsSeqColimit c → T.isConn L) ∧
      (SeqColimitCompatible T →
        ∀ (D DT : SeqDiag C.toCat) (p : SeqNat D DT)
          (L LT : C.Obj) (c : SeqCocone D L) (cT : SeqCocone DT LT)
          (pL : C.Hom L LT),
          (∀ n : Nat, IsTruncM1 T (D.obj n) (DT.obj n) (p.comp n)) →
          IsSeqColimit c → IsSeqColimit cT →
          (∀ n : Nat, C.comp pL (c.leg n) = C.comp (cT.leg n) (p.comp n)) →
          IsTruncM1 T L LT pL)) ∧
    (∃ (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S),
      ¬ IsTrivialCat (ConnectiveCat T) ∧
      ¬ HasUniversalInitial (ConnectiveCat T) ∧
      ¬ HasStrictInitial (ConnectiveCat T) ∧
      ¬ IsCartesianClosed (ConnectiveCat T) ∧
      HasSeqColimits C.toCat ∧
      SeqColimitCompatible T ∧
      SeqColimitsPreservePullbacks (ConnectiveCat T)) := by
  sorry

end OMA.S_mo_421860
