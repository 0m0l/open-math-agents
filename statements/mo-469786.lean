import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_469786

/-!
# MathOverflow 469786: Tautness vs. Continuity of Cohomology on Paracompact Hausdorff Spaces

Reference: <https://mathoverflow.net/questions/469786>

Let `H*` be a contravariant cohomology functor (e.g. Čech or Alexander–Spanier cohomology):
- **Tautness**: For every paracompact Hausdorff space `X` and closed subspace `A ⊆ X`,
  `colim_{U ⊇ A} H*(U) → H*(A)` is a bijection.
- **Continuity**: For every directed inverse system `{X_i}` of paracompact Hausdorff spaces
  with inverse limit `X = lim X_i`, `colim_i H*(X_i) → H*(X)` is a bijection.

Capel (1954) proved that tautness and continuity are equivalent on compact Hausdorff spaces.
On paracompact Hausdorff spaces, however, they are **NOT equivalent**:
1. **Continuity implies Tautness**: For any subspace `A` of a space `X` satisfying
   regular closedness (`A = ⋂_{F ∈ N_cl(A)} F` and closed neighborhoods are cofinal in open
   neighborhoods — holding for all closed subspaces of regular `T₁`, hence paracompact Hausdorff,
   spaces), `A` is homeomorphic to `lim_{F ∈ N_cl(A)} F`, so continuity on the closed-neighborhood
   inverse system implies tautness at `(X, A)`.
2. **Cofinal Direct-Limit Equivalence (Capel Mechanism)**: Any mutually cofinal pair of
   compatible maps between two directed systems induces a bijection on direct limits, explaining
   how neighborhood cofinality in the compact case equates tautness and continuity.
3. **Tautness of `H⁰(-; ℤ)` (Locally Constant Functions / 0th Čech Cohomology)**:
   For every topological space `X` and subset `A ⊆ X`, `colim_{U ⊇ A} H⁰(U) → H⁰(A)` is
   always injective; whenever `X` is collectionwise normal for `A` (a property of all
   paracompact Hausdorff spaces, and trivially of all discrete spaces), it is also surjective,
   hence `H⁰(-; ℤ)` satisfies tautness.
4. **Non-Degenerate Counterexample (`Tautness ⊬ Continuity` on Paracompact Hausdorff Spaces)**:
   On the inverse system `X_n = {k : ℕ // n ≤ k}` of discrete (hence paracompact Hausdorff)
   spaces with inclusions `X_{n+1} ↪ X_n`, `H⁰(-; ℤ)` is taut on every subset of every `X_n`,
   yet `lim_n X_n = ∅` has trivial `H⁰(∅)` while `colim_n H⁰(X_n)` has distinct classes
   `[0] ≠ [1]`. Hence `H⁰(-; ℤ)` is taut yet **fails continuity**.
5. **Non-Degenerate Positive Witness (Compact / Finite Constant System)**:
   On the constant inverse system `Y_n = Fin 2` (compact discrete Hausdorff), `H⁰(-; ℤ)`
   satisfies continuity and `colim_n H⁰(Y_n)` is non-trivial (`[0] ≠ [1]`).
-/

/-! ## Minimal Topological Spaces, Continuous Maps, and Subspaces -/

/-- A topological space `(X, IsOpen)`. -/
structure TopSpace where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ {ι : Type} (F : ι → Carrier → Prop),
    (∀ i, IsOpen (F i)) → IsOpen (fun x => ∃ i, F i x)

/-- Continuous map `f : X → Y`. -/
structure ContinuousMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  isOpen_preimage : ∀ {U}, Y.IsOpen U → X.IsOpen (fun x => U (toFun x))

/-- Identity continuous map. -/
def ContinuousMap.id (X : TopSpace) : ContinuousMap X X where
  toFun x := x
  isOpen_preimage h := h

/-- Composition of continuous maps. -/
def ContinuousMap.comp {X Y Z : TopSpace}
    (g : ContinuousMap Y Z) (f : ContinuousMap X Y) : ContinuousMap X Z where
  toFun x := g.toFun (f.toFun x)
  isOpen_preimage h := f.isOpen_preimage (g.isOpen_preimage h)

/-- Homeomorphism between topological spaces. -/
structure Homeo (X Y : TopSpace) where
  toMap : ContinuousMap X Y
  invMap : ContinuousMap Y X
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

/-- Subspace topology on `{x : X.Carrier // S x}`. -/
def subspaceTop (X : TopSpace) (S : X.Carrier → Prop) : TopSpace where
  Carrier := { x : X.Carrier // S x }
  IsOpen U := ∃ W : X.Carrier → Prop, X.IsOpen W ∧ ∀ x : { x // S x }, U x ↔ W x.1
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := by
    rintro U V ⟨WU, hWU, hU⟩ ⟨WV, hWV, hV⟩
    exact ⟨fun x => WU x ∧ WV x, X.isOpen_inter hWU hWV,
      fun x => ⟨fun h => ⟨(hU x).mp h.1, (hV x).mp h.2⟩,
                fun h => ⟨(hU x).mpr h.1, (hV x).mpr h.2⟩⟩⟩
  isOpen_sUnion := by
    intro ι F hF
    let Fam := { W' : X.Carrier → Prop //
          X.IsOpen W' ∧ ∀ y : { y // S y }, W' y.1 → ∃ i, F i y }
    refine ⟨fun x => ∃ p : Fam, p.1 x,
      X.isOpen_sUnion (fun p : Fam => p.1) (fun p : Fam => p.2.1), ?_⟩
    intro x
    constructor
    · rintro ⟨i, hi⟩
      rcases hF i with ⟨Wi, hWi, hFi⟩
      exact ⟨⟨Wi, hWi, fun y hy => ⟨i, (hFi y).mpr hy⟩⟩, (hFi x).mp hi⟩
    · rintro ⟨p, hx⟩
      exact p.2.2 x hx

/-- Continuous inclusion `subspaceTop X S → subspaceTop X T` when `S ⊆ T`. -/
def subspaceIncl {X : TopSpace} {S T : X.Carrier → Prop} (hST : ∀ x, S x → T x) :
    ContinuousMap (subspaceTop X S) (subspaceTop X T) where
  toFun x := ⟨x.1, hST x.1 x.2⟩
  isOpen_preimage := by
    rintro U ⟨W, hW, hUW⟩
    exact ⟨W, hW, fun x => hUW ⟨x.1, hST x.1 x.2⟩⟩

/-- Discrete topology on any type `α` (every discrete space is paracompact Hausdorff). -/
def discreteTop (α : Type) : TopSpace where
  Carrier := α
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ := trivial
  isOpen_sUnion _ _ := trivial

/-- Open neighborhood of `A` in `X`. -/
structure OpenNbhd (X : TopSpace) (A : X.Carrier → Prop) where
  set : X.Carrier → Prop
  isOpen : X.IsOpen set
  superset : ∀ x, A x → set x

/-- Closed neighborhood of `A` in `X`, represented constructively via its open complement `compl`
(so membership in the closed neighborhood is `¬ compl x`). -/
structure ClosedNbhd (X : TopSpace) (A : X.Carrier → Prop) where
  compl : X.Carrier → Prop
  compl_open : X.IsOpen compl
  interior : X.Carrier → Prop
  interior_open : X.IsOpen interior
  superset_interior : ∀ x, A x → interior x
  interior_disjoint_compl : ∀ x, interior x → ¬ compl x

/-- Underlying closed set `{x | ¬ F.compl x}` of a closed neighborhood `F`. -/
def ClosedNbhd.set {X : TopSpace} {A : X.Carrier → Prop} (F : ClosedNbhd X A) :
    X.Carrier → Prop :=
  fun x => ¬ F.compl x

/-- Regular closedness witness for `(X, A)`:
(1) `A` equals the intersection of its closed neighborhoods;
(2) every open neighborhood of `A` contains a closed neighborhood of `A`. -/
structure RegularClosed (X : TopSpace) (A : X.Carrier → Prop) : Prop where
  inter_eq : ∀ x, (∀ F : ClosedNbhd X A, F.set x) → A x
  closed_nbhd_cofinal : ∀ U : OpenNbhd X A, ∃ F : ClosedNbhd X A, ∀ x, F.set x → U.set x

/-! ## Directed Preorders, Direct Limits, Inverse Systems, and Contravariant Functors -/

/-- A non-empty directed preorder `(I, ≤)`. -/
structure DirectedPreorder where
  Idx : Type
  base : Idx
  le : Idx → Idx → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

/-- A directed system of sets `{G_i}` over a directed preorder `I`. -/
structure DirSystem where
  dir : DirectedPreorder
  obj : dir.Idx → Type
  map : ∀ {i j}, dir.le i j → obj i → obj j
  map_id : ∀ i x, map (dir.refl i) x = x
  map_comp : ∀ {i j k} (hij : dir.le i j) (hjk : dir.le j k) x,
    map (dir.trans hij hjk) x = map hjk (map hij x)

/-- Equivalence relation defining the direct limit `colim_i G_i`. -/
def DirLimRel (S : DirSystem) (p q : Σ i : S.dir.Idx, S.obj i) : Prop :=
  ∃ (k : S.dir.Idx) (h1 : S.dir.le p.1 k) (h2 : S.dir.le q.1 k),
    S.map h1 p.2 = S.map h2 q.2

/-- Direct limit `colim_i G_i` as a quotient of `Σ i, G_i`. -/
def DirectLimit (S : DirSystem) : Type :=
  Quot (DirLimRel S)

/-- Canonical inclusion `G_i → colim_j G_j`. -/
def dirLimMk (S : DirSystem) (i : S.dir.Idx) (x : S.obj i) : DirectLimit S :=
  Quot.mk (DirLimRel S) ⟨i, x⟩

/-- A mutually cofinal comparison between two directed systems `S` and `T`
(capturing the Capel 1954 cofinality mechanism). -/
structure CofinalComparison (S T : DirSystem) where
  toIdx : S.dir.Idx → T.dir.Idx
  toMap : ∀ i, S.obj i → T.obj (toIdx i)
  to_compat : ∀ {i j} (hij : S.dir.le i j) (x : S.obj i),
    ∃ (k : T.dir.Idx) (h1 : T.dir.le (toIdx i) k) (h2 : T.dir.le (toIdx j) k),
      T.map h1 (toMap i x) = T.map h2 (toMap j (S.map hij x))
  invIdx : T.dir.Idx → S.dir.Idx
  invMap : ∀ j, T.obj j → S.obj (invIdx j)
  inv_compat : ∀ {j₁ j₂} (hj : T.dir.le j₁ j₂) (y : T.obj j₁),
    ∃ (k : S.dir.Idx) (h1 : S.dir.le (invIdx j₁) k) (h2 : S.dir.le (invIdx j₂) k),
      S.map h1 (invMap j₁ y) = S.map h2 (invMap j₂ (T.map hj y))
  left_cofinal : ∀ (i : S.dir.Idx) (x : S.obj i),
    ∃ (k : S.dir.Idx) (h1 : S.dir.le (invIdx (toIdx i)) k) (h2 : S.dir.le i k),
      S.map h1 (invMap (toIdx i) (toMap i x)) = S.map h2 x
  right_cofinal : ∀ (j : T.dir.Idx) (y : T.obj j),
    ∃ (k : T.dir.Idx) (h1 : T.dir.le (toIdx (invIdx j)) k) (h2 : T.dir.le j k),
      T.map h1 (toMap (invIdx j) (invMap j y)) = T.map h2 y

/-- A directed inverse system of topological spaces `{X_i}` over `I`. -/
structure InvSystem where
  dir : DirectedPreorder
  space : dir.Idx → TopSpace
  transMap : ∀ {i j}, dir.le i j → ContinuousMap (space j) (space i)
  trans_id : ∀ i x, (transMap (dir.refl i)).toFun x = x
  trans_comp : ∀ {i j k} (hij : dir.le i j) (hjk : dir.le j k) x,
    (transMap (dir.trans hij hjk)).toFun x = (transMap hij).toFun ((transMap hjk).toFun x)

/-- Carrier of the inverse limit `lim_i X_i`. -/
def InvLimitCarrier (D : InvSystem) : Type :=
  { s : ∀ i : D.dir.Idx, (D.space i).Carrier //
      ∀ {i j} (hij : D.dir.le i j), (D.transMap hij).toFun (s j) = s i }

/-- Inverse limit topological space `lim_i X_i`. -/
def invLimitTop (D : InvSystem) : TopSpace where
  Carrier := InvLimitCarrier D
  IsOpen U :=
    ∀ s : InvLimitCarrier D, U s →
      ∃ (i : D.dir.Idx) (V : (D.space i).Carrier → Prop),
        (D.space i).IsOpen V ∧ V (s.1 i) ∧ ∀ t : InvLimitCarrier D, V (t.1 i) → U t
  isOpen_univ := fun _ _ =>
    ⟨D.dir.base, fun _ => True, (D.space D.dir.base).isOpen_univ, trivial, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U₁ U₂ h1 h2 s hs
    rcases h1 s hs.1 with ⟨i₁, V₁, hV1, hs1, hsub1⟩
    rcases h2 s hs.2 with ⟨i₂, V₂, hV2, hs2, hsub2⟩
    rcases D.dir.directed i₁ i₂ with ⟨k, hk1, hk2⟩
    refine ⟨k, fun x => V₁ ((D.transMap hk1).toFun x) ∧ V₂ ((D.transMap hk2).toFun x),
      (D.space k).isOpen_inter ((D.transMap hk1).isOpen_preimage hV1)
                               ((D.transMap hk2).isOpen_preimage hV2),
      ⟨by rw [s.2 hk1]; exact hs1, by rw [s.2 hk2]; exact hs2⟩, ?_⟩
    intro t ht
    exact ⟨hsub1 t (by rw [← t.2 hk1]; exact ht.1), hsub2 t (by rw [← t.2 hk2]; exact ht.2)⟩
  isOpen_sUnion := by
    intro ι F hF s hs
    rcases hs with ⟨j, hj⟩
    rcases hF j s hj with ⟨i, V, hV, hsi, hsub⟩
    exact ⟨i, V, hV, hsi, fun t ht => ⟨j, hsub t ht⟩⟩

/-- Canonical continuous projection `lim_j X_j → X_i`. -/
def invLimitProj (D : InvSystem) (i : D.dir.Idx) : ContinuousMap (invLimitTop D) (D.space i) where
  toFun s := s.1 i
  isOpen_preimage := fun {U} hU _ hs => ⟨i, U, hU, hs, fun _ ht => ht⟩

/-- A contravariant cohomology-like functor `F : TopSpaceᵒᵖ → Type`. -/
structure ContraFunctor where
  obj : TopSpace → Type
  map : ∀ {X Y : TopSpace}, ContinuousMap X Y → obj Y → obj X
  map_id : ∀ (X : TopSpace) (x : obj X), map (ContinuousMap.id X) x = x
  map_comp : ∀ {X Y Z : TopSpace} (g : ContinuousMap Y Z) (f : ContinuousMap X Y) (x : obj Z),
    map (ContinuousMap.comp g f) x = map f (map g x)
  map_congr : ∀ {X Y : TopSpace} (f₁ f₂ : ContinuousMap X Y),
    (∀ x, f₁.toFun x = f₂.toFun x) → ∀ u, map f₁ u = map f₂ u

/-- Directed system `i ↦ F(X_i)` obtained by applying `F` to an inverse system `D`. -/
def applyFunctor (F : ContraFunctor) (D : InvSystem) : DirSystem where
  dir := D.dir
  obj i := F.obj (D.space i)
  map hij u := F.map (D.transMap hij) u
  map_id i u := by
    rw [F.map_congr (D.transMap (D.dir.refl i)) (ContinuousMap.id (D.space i)) (D.trans_id i),
        F.map_id]
  map_comp hij hjk u := by
    rw [F.map_congr (D.transMap (D.dir.trans hij hjk))
          (ContinuousMap.comp (D.transMap hij) (D.transMap hjk)) (D.trans_comp hij hjk),
        F.map_comp]

/-- Canonical comparison map `colim_i F(X_i) → F(lim_i X_i)`. -/
def continuityMap (F : ContraFunctor) (D : InvSystem) :
    DirectLimit (applyFunctor F D) → F.obj (invLimitTop D) :=
  Quot.lift (fun p => F.map (invLimitProj D p.1) p.2) (fun p q hrel => by
    rcases hrel with ⟨k, h1, h2, heq⟩
    dsimp [applyFunctor] at heq
    have hcomp1 : F.map (invLimitProj D p.1) p.2 =
        F.map (invLimitProj D k) (F.map (D.transMap h1) p.2) :=
      Eq.trans (F.map_congr (invLimitProj D p.1) (ContinuousMap.comp (D.transMap h1) (invLimitProj D k))
        (fun s => (s.2 h1).symm) p.2) (F.map_comp (D.transMap h1) (invLimitProj D k) p.2)
    have hcomp2 : F.map (invLimitProj D q.1) q.2 =
        F.map (invLimitProj D k) (F.map (D.transMap h2) q.2) :=
      Eq.trans (F.map_congr (invLimitProj D q.1) (ContinuousMap.comp (D.transMap h2) (invLimitProj D k))
        (fun s => (s.2 h2).symm) q.2) (F.map_comp (D.transMap h2) (invLimitProj D k) q.2)
    rw [hcomp1, hcomp2, heq])

/-- **Continuity property** of `F` on an inverse system `D`. -/
def IsContinuousAt (F : ContraFunctor) (D : InvSystem) : Prop :=
  Function.Bijective (continuityMap F D)

/-- Directed inverse system of open neighborhoods of `A` in `X` (ordered by reverse inclusion). -/
def openNbhdSystem (X : TopSpace) (A : X.Carrier → Prop) : InvSystem where
  dir :=
    { Idx := OpenNbhd X A
      base := ⟨fun _ => True, X.isOpen_univ, fun _ _ => trivial⟩
      le U V := ∀ x, V.set x → U.set x
      refl _ _ h := h
      trans h1 h2 x hx := h1 x (h2 x hx)
      directed U V :=
        ⟨⟨fun x => U.set x ∧ V.set x, X.isOpen_inter U.isOpen V.isOpen,
          fun x hx => ⟨U.superset x hx, V.superset x hx⟩⟩,
         fun _ h => h.1, fun _ h => h.2⟩ }
  space U := subspaceTop X U.set
  transMap h := subspaceIncl h
  trans_id _ _ := rfl
  trans_comp _ _ _ := rfl

/-- Directed inverse system of closed neighborhoods of `A` in `X` (ordered by reverse inclusion). -/
def closedNbhdSystem (X : TopSpace) (A : X.Carrier → Prop) : InvSystem where
  dir :=
    { Idx := ClosedNbhd X A
      base :=
        { compl := fun _ => False
          compl_open := by
            have h0 : (fun _ : X.Carrier => False) =
                (fun x : X.Carrier => ∃ i : Empty, (Empty.elim i : X.Carrier → Prop) x) := by
              funext _; exact propext ⟨False.elim, fun ⟨i, _⟩ => Empty.elim i⟩
            rw [h0]
            exact X.isOpen_sUnion (fun i : Empty => (Empty.elim i : X.Carrier → Prop))
              (fun i => Empty.elim i)
          interior := fun _ => True
          interior_open := X.isOpen_univ
          superset_interior := fun _ _ => trivial
          interior_disjoint_compl := fun _ _ h => h }
      le F₁ F₂ := ∀ x, F₂.set x → F₁.set x
      refl _ _ h := h
      trans h1 h2 x hx := h1 x (h2 x hx)
      directed F₁ F₂ :=
        ⟨{ compl := fun x => ∃ b : Bool, if b then F₁.compl x else F₂.compl x
           compl_open :=
             X.isOpen_sUnion (fun b : Bool => fun x => if b then F₁.compl x else F₂.compl x)
               (fun b => by cases b; exact F₂.compl_open; exact F₁.compl_open)
           interior := fun x => F₁.interior x ∧ F₂.interior x
           interior_open := X.isOpen_inter F₁.interior_open F₂.interior_open
           superset_interior := fun x hx => ⟨F₁.superset_interior x hx, F₂.superset_interior x hx⟩
           interior_disjoint_compl := fun x hx hc => by
             rcases hc with ⟨b, hb⟩
             cases b
             · exact F₂.interior_disjoint_compl x hx.2 hb
             · exact F₁.interior_disjoint_compl x hx.1 hb },
         fun x hx h1 => hx ⟨true, h1⟩,
         fun x hx h2 => hx ⟨false, h2⟩⟩ }
  space F := subspaceTop X F.set
  transMap h := subspaceIncl h
  trans_id _ _ := rfl
  trans_comp _ _ _ := rfl

/-- Canonical tautness comparison map `colim_{U ⊇ A} F(U) → F(A)`. -/
def tautnessMap (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) :
    DirectLimit (applyFunctor F (openNbhdSystem X A)) → F.obj (subspaceTop X A) :=
  Quot.lift (fun p => F.map (subspaceIncl p.1.superset) p.2) (fun p q hrel => by
    rcases hrel with ⟨W, h1, h2, heq⟩
    dsimp [applyFunctor, openNbhdSystem] at heq
    have hcomp1 : F.map (subspaceIncl p.1.superset) p.2 =
        F.map (subspaceIncl W.superset) (F.map (subspaceIncl h1) p.2) :=
      Eq.trans (F.map_congr (subspaceIncl p.1.superset)
        (ContinuousMap.comp (subspaceIncl h1) (subspaceIncl W.superset))
        (fun _ => rfl) p.2) (F.map_comp (subspaceIncl h1) (subspaceIncl W.superset) p.2)
    have hcomp2 : F.map (subspaceIncl q.1.superset) q.2 =
        F.map (subspaceIncl W.superset) (F.map (subspaceIncl h2) q.2) :=
      Eq.trans (F.map_congr (subspaceIncl q.1.superset)
        (ContinuousMap.comp (subspaceIncl h2) (subspaceIncl W.superset))
        (fun _ => rfl) q.2) (F.map_comp (subspaceIncl h2) (subspaceIncl W.superset) q.2)
    rw [hcomp1, hcomp2, heq])

/-- **Tautness property** of `F` at `(X, A)`. -/
def IsTautAt (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) : Prop :=
  Function.Bijective (tautnessMap F X A)

/-! ## 0th Čech / Alexander–Spanier Cohomology `H⁰(-; ℤ)` (Locally Constant Functions) -/

/-- Locally constant `ℤ`-valued function on a topological space `X` (`H⁰(X; ℤ)`). -/
structure LocConst (X : TopSpace) where
  toFun : X.Carrier → Int
  isOpen_fiber : ∀ m : Int, X.IsOpen (fun x => toFun x = m)

/-- The contravariant 0th Čech / Alexander–Spanier cohomology functor `H⁰(-; ℤ)`. -/
def h0Functor : ContraFunctor where
  obj X := LocConst X
  map f g :=
    { toFun := fun x => g.toFun (f.toFun x)
      isOpen_fiber := fun m => f.isOpen_preimage (g.isOpen_fiber m) }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  map_congr f₁ f₂ h g := by
    cases g with
    | mk toFun _ =>
      congr 1
      funext x
      rw [h x]

/-- Collectionwise normality separation property for `(X, A)` with respect to `ℤ`-valued
locally constant functions on `A`: every locally constant function `f : A → ℤ` has its fibers
separated by pairwise disjoint open sets in `X` (a classical property of all paracompact
Hausdorff spaces, and trivially of all discrete spaces). -/
def FiberSeparable (X : TopSpace) (A : X.Carrier → Prop) : Prop :=
  ∀ f : LocConst (subspaceTop X A),
    ∃ sep : X.Carrier → Option Int,
      (∀ m : Int, X.IsOpen (fun x => sep x = some m)) ∧
      (∀ x : { x // A x }, sep x.1 = some (f.toFun x))

/-! ## Concrete Inverse Systems: Discrete Paracompact Tails vs. Compact Finite Constant -/

/-- Standard directed preorder `(ℕ, ≤)`. -/
def natDir : DirectedPreorder where
  Idx := Nat
  base := 0
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans
  directed i j := ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

/-- Discrete paracompact Hausdorff inverse system of tails `X_n = {k : ℕ // n ≤ k}`
with inclusion transition maps `X_{m} ↪ X_{n}` for `n ≤ m`. -/
def tailInvSystem : InvSystem where
  dir := natDir
  space := fun (n : Nat) => discreteTop { k : Nat // n ≤ k }
  transMap hij :=
    { toFun := fun x => ⟨x.1, Nat.le_trans hij x.2⟩
      isOpen_preimage := fun _ => trivial }
  trans_id _ _ := rfl
  trans_comp _ _ _ := rfl

/-- Compact discrete Hausdorff constant inverse system `Y_n = Fin 2` with identity transitions. -/
def constFin2InvSystem : InvSystem where
  dir := natDir
  space _ := discreteTop (Fin 2)
  transMap _ := ContinuousMap.id (discreteTop (Fin 2))
  trans_id _ _ := rfl
  trans_comp _ _ _ := rfl

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 469786 — Tautness vs. Continuity of Cohomology)**:
1. **Continuity implies Tautness**: For any topological space `X` and subspace `A` satisfying
   `RegularClosed X A`, `subspaceTop X A` is homeomorphic to `invLimitTop (closedNbhdSystem X A)`,
   and any contravariant functor `F` satisfying `IsContinuousAt F (closedNbhdSystem X A)` satisfies
   `IsTautAt F X A`.
2. **Cofinal Direct-Limit Equivalence (Capel Mechanism)**: Any `CofinalComparison S T` induces
   an explicit bijection `DirectLimit S ≃ DirectLimit T`.
3. **Tautness of `H⁰(-; ℤ)`**: For any topological space `X` and subset `A ⊆ X`,
   `tautnessMap h0Functor X A` is always injective; if `FiberSeparable X A` holds (as in every
   paracompact Hausdorff or discrete space), then `IsTautAt h0Functor X A` holds.
4. **Non-Degenerate Counterexample (`Tautness ⊬ Continuity` on Paracompact Hausdorff Spaces)**:
   On the discrete paracompact Hausdorff inverse system `tailInvSystem` (`X_n = {k : ℕ // n ≤ k}`):
   - `∀ n (A : (tailInvSystem.space n).Carrier → Prop), IsTautAt h0Functor (tailInvSystem.space n) A`,
   - `invLimitTop tailInvSystem` has empty carrier (`IsEmpty`),
   - `∃ u v : DirectLimit (applyFunctor h0Functor tailInvSystem), u ≠ v`,
   - `¬ IsContinuousAt h0Functor tailInvSystem`.
5. **Non-Degenerate Positive Witness (Compact Constant System)**:
   On `constFin2InvSystem` (`Y_n = Fin 2`), `IsContinuousAt h0Functor constFin2InvSystem` holds
   and `DirectLimit (applyFunctor h0Functor constFin2InvSystem)` has two distinct elements. -/
theorem main :
    -- (1) Continuity implies Tautness for regular closed subspaces
    (∀ (X : TopSpace) (A : X.Carrier → Prop), RegularClosed X A →
      Nonempty (Homeo (subspaceTop X A) (invLimitTop (closedNbhdSystem X A))) ∧
      (∀ (F : ContraFunctor),
        IsContinuousAt F (closedNbhdSystem X A) → IsTautAt F X A)) ∧
    -- (2) Mutual cofinality induces a bijection on direct limits
    (∀ (S T : DirSystem), CofinalComparison S T → Nonempty (DirectLimit S ≃ DirectLimit T)) ∧
    -- (3) H⁰(-; ℤ) is unconditionally taut-injective and taut under fiber separation
    (∀ (X : TopSpace) (A : X.Carrier → Prop),
      Function.Injective (tautnessMap h0Functor X A) ∧
      (FiberSeparable X A → IsTautAt h0Functor X A)) ∧
    -- (4) Non-degenerate counterexample: H⁰(-; ℤ) is taut on every discrete tail space, yet not continuous
    ((∀ (n : tailInvSystem.dir.Idx) (A : (tailInvSystem.space n).Carrier → Prop),
        IsTautAt h0Functor (tailInvSystem.space n) A) ∧
     ((invLimitTop tailInvSystem).Carrier → False) ∧
     (∃ u v : DirectLimit (applyFunctor h0Functor tailInvSystem), u ≠ v) ∧
     ¬ IsContinuousAt h0Functor tailInvSystem) ∧
    -- (5) Non-degenerate positive witness: H⁰(-; ℤ) is continuous and non-trivial on Fin 2 constant system
    (IsContinuousAt h0Functor constFin2InvSystem ∧
      ∃ u v : DirectLimit (applyFunctor h0Functor constFin2InvSystem), u ≠ v) := by
  sorry

end OMA.S_mo_469786
