import Mathlib.Init

/-!
# mo-256732: The Segal Machine, Basepoints for Gamma-Spaces, and Non-Connective Topological K-Theory via Bott Periodicity

This formalization addresses both questions of MathOverflow 256732 from first principles:

1. **Part 1 (Basepoints in Segal's Gamma-space machine)**:
   In the category `GammaOp` of pointed finite sets `n_+ = Option (Fin n)` and
   basepoint-preserving maps, `0_+` is a zero object (both initial and terminal).
   - Every **reduced** Gamma-space `A : GammaOp -> H` (`A(0_+) = *`) canonically
     lifts to a **pointed** Gamma-space `GammaOp -> PtSpace H` via `A(0_+ -> n_+)`,
     with every structure map `A(f)` automatically basepoint-preserving.
   - More generally, for any **special** Gamma-space (`A(0_+) -> *` is a weak
     equivalence) equipped with any point `x0 : * -> A(0_+)`, the induced pointed
     Gamma-space structure is unique on `pi0` (independent of `x0`).
   - **No disjoint basepoint**: Adjoining a disjoint basepoint `X |-> X_+ = X ⊔ *`
     objectwise to any Gamma-space with `A(0_+)` non-empty (in particular any
     special Gamma-space) **destroys the Segal condition**, because
     `pi0(A(0_+)_+) ≃ Option(pi0(A(0_+)))` has at least two distinct components
     and therefore cannot be weakly equivalent to `*`.

2. **Part 2 (From connective Segal K-theory to non-connective K-theory via Bott periodicity)**:
   Given a connective positive `Omega`-spectrum `ku = (E_n)_{n >= 0}` (as output by
   Segal's machine applied to the symmetric monoidal category of finitely generated
   projective modules over a `C*`-algebra) together with a Bott periodicity weak
   equivalence `beta : Omega E_1 ->~ Omega^2 (Omega E_1)` on the group-completed
   zeroth space `K^gp = Omega E_1`:
   - The group-completed connective `Omega`-spectrum `ku^gp` and the explicit
     2-periodic non-connective `Omega`-spectrum `KU` (`KU_{2j} = K^gp`,
     `KU_{2j+1} = Omega K^gp`, structure maps `beta` and `id`) are both genuine
     `Omega`-spectra.
   - `KU` agrees with `ku^gp` on all non-negative homotopy groups
     `pi_k(ku^gp) ≃ pi_k(KU)` (`k : Nat`), and is **2-periodic in all integer
     degrees** `pi_m(KU) ≃ pi_{m+2}(KU)` (`m : Int`).
   - When `ku` is connective (`pi_0(E_n) ≃ Unit` for `n >= 1`), all negative
     homotopy groups of `ku^gp` are trivial (`Unit`), whereas `KU` has
     `pi_{-2j-2}(KU) ≃ K_0` and `pi_{-2j-1}(KU) ≃ K_1`.
   - Any 2-periodic `Omega`-spectrum agreeing with `ku^gp` in degrees `0` and `1`
     has canonically equivalent homotopy groups to `KU` in every integer degree
     `m : Int`.

3. **Part 3 (Concrete non-degenerate realization)**:
   Constructs a concrete `LoopSystem` of component-indexed graded homotopy types
   `Sigma (I : Type), I -> (Nat -> Type)`, instantiating a strictly reduced
   special Gamma-space, a connective positive `Omega`-spectrum `ku` modeling
   `C(S^1)` (`K_0 = Z`, `K_1 = Z`), its Bott periodicity equivalence, and its
   non-connective 2-periodic `Omega`-spectrum `KU` with explicitly non-trivial
   negative homotopy groups (`0 != 1` in both `pi_{-1}(KU)` and `pi_{-2}(KU)`).
-/

namespace OMA.S_mo_256732

/-! ### 1. Constructive Equivalences and Pointed Finite Sets (`Gamma^op = Fin_*`) -/

/-- A function is bijective constructively if it has a two-sided inverse. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- Constructive existence of a bijection between two types. -/
def HasEquiv (α β : Type) : Prop :=
  ∃ (f : α → β) (g : β → α), (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- Morphisms in `Gamma^op = Fin_*` from `m_+ = Option (Fin m)` to `n_+ = Option (Fin n)`. -/
structure GammaOpHom (m n : Nat) where
  toFun : Option (Fin m) → Option (Fin n)
  map_base : toFun none = none

/-- Identity morphism in `Gamma^op`. -/
def gammaId (n : Nat) : GammaOpHom n n where
  toFun := fun x => x
  map_base := rfl

/-- Composition in `Gamma^op`. -/
def gammaComp {l m n : Nat} (f : GammaOpHom l m) (g : GammaOpHom m n) : GammaOpHom l n where
  toFun := fun x => g.toFun (f.toFun x)
  map_base := by rw [f.map_base, g.map_base]

/-- Unique morphism `0_+ -> n_+` witnessing initiality of `0_+` in `Gamma^op`. -/
def zeroTo (n : Nat) : GammaOpHom 0 n where
  toFun := fun _ => none
  map_base := rfl

/-- The `i`-th Segal inert projection `rho_i : n_+ -> 1_+` (`i : Fin n`). -/
def segalProj (n : Nat) (i : Fin n) : GammaOpHom n 1 where
  toFun := fun x =>
    match x with
    | none => none
    | some j => if j.val = i.val then some ⟨0, Nat.zero_lt_one⟩ else none
  map_base := rfl

/-! ### 2. Homotopy Category of Spaces, Disjoint Basepoint, and Loop Spaces -/

/-- A category of spaces with weak equivalences, finite products, disjoint basepoint
    (`X |-> X ⊔ *`), and a `pi0` invariant functor. -/
structure HomotopySpaceCat where
  Space : Type
  Map : Space → Space → Type
  id : ∀ X, Map X X
  comp : ∀ {X Y Z}, Map X Y → Map Y Z → Map X Z
  id_comp : ∀ {X Y} (f : Map X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Map X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Map W X) (g : Map X Y) (h : Map Y Z),
    comp (comp f g) h = comp f (comp g h)
  -- Weak equivalences (containing identities and satisfying 2-out-of-3)
  IsWE : ∀ {X Y}, Map X Y → Prop
  we_id : ∀ X, IsWE (id X)
  we_comp : ∀ {X Y Z} {f : Map X Y} {g : Map Y Z}, IsWE f → IsWE g → IsWE (comp f g)
  we_two_of_three_left : ∀ {X Y Z} {f : Map X Y} {g : Map Y Z},
    IsWE g → IsWE (comp f g) → IsWE f
  we_two_of_three_right : ∀ {X Y Z} {f : Map X Y} {g : Map Y Z},
    IsWE f → IsWE (comp f g) → IsWE g
  -- Terminal object and binary products
  pt : Space
  toPt : ∀ X, Map X pt
  toPt_unique : ∀ {X} (f g : Map X pt), f = g
  prod : Space → Space → Space
  fst : ∀ X Y, Map (prod X Y) X
  snd : ∀ X Y, Map (prod X Y) Y
  pair : ∀ {Z X Y}, Map Z X → Map Z Y → Map Z (prod X Y)
  pair_fst : ∀ {Z X Y} (f : Map Z X) (g : Map Z Y), comp (pair f g) (fst X Y) = f
  pair_snd : ∀ {Z X Y} (f : Map Z X) (g : Map Z Y), comp (pair f g) (snd X Y) = g
  pair_unique : ∀ {Z X Y} (h₁ h₂ : Map Z (prod X Y)),
    comp h₁ (fst X Y) = comp h₂ (fst X Y) →
    comp h₁ (snd X Y) = comp h₂ (snd X Y) → h₁ = h₂
  -- Disjoint basepoint functor `X |-> X_+ = X ⊔ *`
  addDisjointPt : Space → Space
  disjointMap : ∀ {X Y}, Map X Y → Map (addDisjointPt X) (addDisjointPt Y)
  disjointMap_id : ∀ X, disjointMap (id X) = id (addDisjointPt X)
  disjointMap_comp : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z),
    disjointMap (comp f g) = comp (disjointMap f) (disjointMap g)
  disjointInl : ∀ X, Map X (addDisjointPt X)
  disjointBase : ∀ X, Map pt (addDisjointPt X)
  disjointRec : ∀ {X Y}, Map X Y → Map pt Y → Map (addDisjointPt X) Y
  disjointRec_inl : ∀ {X Y} (f : Map X Y) (p : Map pt Y),
    comp (disjointInl X) (disjointRec f p) = f
  disjointRec_base : ∀ {X Y} (f : Map X Y) (p : Map pt Y),
    comp (disjointBase X) (disjointRec f p) = p
  disjointRec_unique : ∀ {X Y} (h₁ h₂ : Map (addDisjointPt X) Y),
    comp (disjointInl X) h₁ = comp (disjointInl X) h₂ →
    comp (disjointBase X) h₁ = comp (disjointBase X) h₂ → h₁ = h₂
  -- Path-component invariant `pi0`
  pi0 : Space → Type
  pi0_map : ∀ {X Y}, Map X Y → pi0 X → pi0 Y
  pi0_map_id : ∀ X (x : pi0 X), pi0_map (id X) x = x
  pi0_map_comp : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z) (x : pi0 X),
    pi0_map (comp f g) x = pi0_map g (pi0_map f x)
  pi0_we : ∀ {X Y} {f : Map X Y}, IsWE f → IsBijective (pi0_map f)
  pi0_pt : HasEquiv (pi0 pt) Unit
  pi0_disjoint : ∀ X, HasEquiv (pi0 (addDisjointPt X)) (Option (pi0 X))

/-- Iterated `n`-fold finite product `X^n` in `H`, with `X^0 = pt`. -/
def iterProd (H : HomotopySpaceCat) (X : H.Space) : Nat → H.Space
  | 0 => H.pt
  | n + 1 => H.prod X (iterProd H X n)

/-- Universal tuple map `Y -> X^n` induced by `n` maps `Y -> X`. -/
def tupleMap (H : HomotopySpaceCat) {Y X : H.Space} :
    ∀ n, (Fin n → H.Map Y X) → H.Map Y (iterProd H X n)
  | 0, _ => H.toPt Y
  | n + 1, fs =>
      H.pair (fs ⟨0, Nat.zero_lt_succ n⟩)
        (tupleMap H n (fun i => fs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- A pointed space in `H`. -/
structure PtSpace (H : HomotopySpaceCat) where
  space : H.Space
  base : H.Map H.pt space

/-- A basepoint-preserving morphism between pointed spaces in `H`. -/
structure PtMap {H : HomotopySpaceCat} (X Y : PtSpace H) where
  map : H.Map X.space Y.space
  preserves_base : H.comp X.base map = Y.base

/-- Identity pointed morphism. -/
def ptId {H : HomotopySpaceCat} (X : PtSpace H) : PtMap X X where
  map := H.id X.space
  preserves_base := H.comp_id X.base

/-- Composition of pointed morphisms. -/
def ptComp {H : HomotopySpaceCat} {X Y Z : PtSpace H} (f : PtMap X Y) (g : PtMap Y Z) :
    PtMap X Z where
  map := H.comp f.map g.map
  preserves_base := by rw [← H.comp_assoc, f.preserves_base, g.preserves_base]

/-- A loop space system `Omega : PtSpace H -> PtSpace H` preserving weak equivalences. -/
structure LoopSystem where
  H : HomotopySpaceCat
  loop : PtSpace H → PtSpace H
  loopMap : ∀ {X Y : PtSpace H}, PtMap X Y → PtMap (loop X) (loop Y)
  loopMap_id : ∀ X, loopMap (ptId X) = ptId (loop X)
  loopMap_comp : ∀ {X Y Z : PtSpace H} (f : PtMap X Y) (g : PtMap Y Z),
    loopMap (ptComp f g) = ptComp (loopMap f) (loopMap g)
  loop_preserves_we : ∀ {X Y : PtSpace H} (f : PtMap X Y),
    H.IsWE f.map → H.IsWE (loopMap f).map

/-- Iterated loop space `Omega^k X`. -/
def iterLoop (L : LoopSystem) : Nat → PtSpace L.H → PtSpace L.H
  | 0, X => X
  | k + 1, X => L.loop (iterLoop L k X)

/-- Iterated loop functor on pointed maps `Omega^k f`. -/
def iterLoopMap (L : LoopSystem) : ∀ k {X Y : PtSpace L.H},
    PtMap X Y → PtMap (iterLoop L k X) (iterLoop L k Y)
  | 0, _, _, f => f
  | k + 1, _, _, f => L.loopMap (iterLoopMap L k f)

/-- The `k`-th homotopy set/group `pi_k(X) := pi_0(Omega^k X)`. -/
def homotopySet (L : LoopSystem) (k : Nat) (X : PtSpace L.H) : Type :=
  L.H.pi0 (iterLoop L k X).space

/-! ### 3. Segal Gamma-Spaces, Specialness, Reducedness, and Disjoint Basepoints -/

/-- An unpointed Segal Gamma-space: a functor `Gamma^op -> H`. -/
structure GammaSpace (H : HomotopySpaceCat) where
  obj : Nat → H.Space
  map : ∀ {m n : Nat}, GammaOpHom m n → H.Map (obj m) (obj n)
  map_id : ∀ n, map (gammaId n) = H.id (obj n)
  map_comp : ∀ {l m n : Nat} (f : GammaOpHom l m) (g : GammaOpHom m n),
    map (gammaComp f g) = H.comp (map f) (map g)

/-- The `n`-th Segal comparison map `A(n_+) -> A(1_+)^n` (for `n = 0`, `A(0_+) -> *`). -/
def segalMap {H : HomotopySpaceCat} (A : GammaSpace H) (n : Nat) :
    H.Map (A.obj n) (iterProd H (A.obj 1) n) :=
  tupleMap H n (fun i => A.map (segalProj n i))

/-- A Gamma-space `A` is **special** if every Segal map `A(n_+) -> A(1_+)^n`
    (including `n = 0`, i.e., `A(0_+) -> *`) is a weak equivalence. -/
def IsSpecial {H : HomotopySpaceCat} (A : GammaSpace H) : Prop :=
  ∀ n : Nat, H.IsWE (segalMap A n)

/-- A Gamma-space `A` is **reduced** if `A(0_+) = *` strictly. -/
def IsReduced {H : HomotopySpaceCat} (A : GammaSpace H) : Prop :=
  A.obj 0 = H.pt

/-- A pointed Gamma-space: a functor `Gamma^op -> PtSpace H`. -/
structure PtGammaSpace (H : HomotopySpaceCat) where
  obj : Nat → PtSpace H
  map : ∀ {m n : Nat}, GammaOpHom m n → PtMap (obj m) (obj n)
  map_id : ∀ n, map (gammaId n) = ptId (obj n)
  map_comp : ∀ {l m n : Nat} (f : GammaOpHom l m) (g : GammaOpHom m n),
    map (gammaComp f g) = ptComp (map f) (map g)

/-- Adjoining a disjoint basepoint `X |-> X_+ = X ⊔ *` objectwise to a Gamma-space. -/
def adjoinDisjointPt {H : HomotopySpaceCat} (A : GammaSpace H) : GammaSpace H where
  obj := fun n => H.addDisjointPt (A.obj n)
  map := fun f => H.disjointMap (A.map f)
  map_id := fun n => by rw [A.map_id n, H.disjointMap_id]
  map_comp := fun f g => by rw [A.map_comp f g, H.disjointMap_comp]

/-! ### 4. Connective Positive Omega-Spectra, Non-Connective Omega-Spectra, and Bott Periodicity -/

/-- A positive `Omega`-spectrum (as produced by Segal's machine):
    `E_n -> Omega E_{n+1}` is a weak equivalence for all `n >= 1`,
    while `E_0 -> Omega E_1` is the group completion map. -/
structure PosOmegaSpectrum (L : LoopSystem) where
  level : Nat → PtSpace L.H
  structMap : ∀ n : Nat, PtMap (level n) (L.loop (level (n + 1)))
  isPosOmega : ∀ n : Nat, 1 ≤ n → L.H.IsWE (structMap n).map

/-- A positive `Omega`-spectrum is **connective** if every delooping `E_n`
    (`n >= 1`) is connected (`pi_0(E_n) ≃ Unit`). -/
def IsConnectivePosOmega (L : LoopSystem) (E : PosOmegaSpectrum L) : Prop :=
  ∀ n : Nat, 1 ≤ n → HasEquiv (L.H.pi0 (E.level n).space) Unit

/-- A genuine sequential `Omega`-spectrum: `E_n -> Omega E_{n+1}` is a weak
    equivalence for every `n : Nat`. -/
structure OmegaSpectrum (L : LoopSystem) where
  level : Nat → PtSpace L.H
  structMap : ∀ n : Nat, PtMap (level n) (L.loop (level (n + 1)))
  isOmega : ∀ n : Nat, L.H.IsWE (structMap n).map

/-- A morphism of `Omega`-spectra. -/
structure SpectrumMap (L : LoopSystem) (E F : OmegaSpectrum L) where
  levelMap : ∀ n : Nat, PtMap (E.level n) (F.level n)
  comm : ∀ n : Nat,
    ptComp (E.structMap n) (L.loopMap (levelMap (n + 1))) =
    ptComp (levelMap n) (F.structMap n)

/-- Stable homotopy groups `pi_m(E)` for all integers `m : Int` of an `Omega`-spectrum:
    - for `m = ofNat k >= 0`: `pi_k(E_0) = pi_0(Omega^k E_0)`;
    - for `m = negSucc k = -(k + 1) < 0`: `pi_0(E_{k + 1})`. -/
def stablePi (L : LoopSystem) (E : OmegaSpectrum L) : Int → Type
  | Int.ofNat k => homotopySet L k (E.level 0)
  | Int.negSucc k => L.H.pi0 (E.level (k + 1)).space

/-- Bott periodicity data on the group-completed zeroth space `K^gp = Omega E_1`
    of a connective Segal spectrum `E`: a pointed weak equivalence
    `beta : Omega E_1 ->~ Omega^2 (Omega E_1)`. -/
structure BottPeriodicityData (L : LoopSystem) (E : PosOmegaSpectrum L) where
  bottMap : PtMap (L.loop (E.level 1)) (iterLoop L 2 (L.loop (E.level 1)))
  bott_we : L.H.IsWE bottMap.map

/-! ### 5. Main Theorem (Parts 1, 2, and 3) -/

/--
**Main Theorem (mo-256732)**:

1. **Part 1 (Basepoints in Segal's Gamma-space machine)**:
   - (1a) Every reduced Gamma-space `A` (`A(0_+) = *`) canonically lifts to a
     pointed Gamma-space `P` with underlying spaces `(P.obj n).space = A.obj n`
     and underlying maps `(P.map f).map = A.map f` (no disjoint basepoint needed).
   - (1b) For any special Gamma-space `A` and any two points `x0, y0 : * -> A(0_+)`,
     each induces a pointed Gamma-space lifting `A`, and the resulting basepoints
     at every level `n` lie in the same connected component of `pi_0(A(n_+))`.
   - (1c) For any special Gamma-space `A`, adjoining a disjoint basepoint
     `adjoinDisjointPt A` **never** yields a special Gamma-space
     (`¬ IsSpecial (adjoinDisjointPt A)`).

2. **Part 2 (Non-connective K-theory spectrum from connective Segal K-theory via Bott periodicity)**:
   For any `LoopSystem L`, any positive `Omega`-spectrum `E` (connective Segal
   output), and any `BottPeriodicityData L E`:
   - There exist the group-completed connective `Omega`-spectrum `ku_gp` and the
     2-periodic non-connective `Omega`-spectrum `KU` such that:
     - (2a) `KU` agrees with `ku_gp` in all non-negative degrees:
       `∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.ofNat k)) (stablePi L KU (Int.ofNat k))`.
     - (2b) `KU` is strictly 2-periodic in **all** integer degrees:
       `∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))`.
     - (2c) Negative degrees of `KU` recover `K_0 = pi_0(Omega E_1)` in even
       negative degrees and `K_1 = pi_1(Omega E_1)` in odd negative degrees,
       whereas if `E` is connective (`IsConnectivePosOmega L E`), every negative
       homotopy group of `ku_gp` is trivial (`Unit`).
     - (2d) Any 2-periodic `Omega`-spectrum `F` agreeing with `ku_gp` in degrees
       `0` and `1` satisfies `∀ m : Int, HasEquiv (stablePi L F m) (stablePi L KU m)`.
     - (2e) Any `SpectrumMap L ku_gp KU` whose level-0 map is a weak equivalence
       induces bijections on all non-negative homotopy groups `pi_k` (`k : Nat`).

3. **Part 3 (Non-degenerate realization)**:
   There exists a concrete `LoopSystem L`, a reduced special Gamma-space `A`
   (whose disjoint-basepoint version is not special), a connective positive
   `Omega`-spectrum `E` with `BottPeriodicityData L E`, and its non-connective
   2-periodic `Omega`-spectrum `KU` such that:
   - `E` is connective (`IsConnectivePosOmega L E`),
   - both `stablePi L KU (-1)` and `stablePi L KU (-2)` contain two distinct
     elements (witnessing non-trivial negative K-groups `K_{-1}` and `K_{-2}`),
   - and `KU` is 2-periodic in all integer degrees.
-/
theorem main :
    -- Part 1: Basepoints for Segal Gamma-spaces
    (∀ (H : HomotopySpaceCat) (A : GammaSpace H),
      (IsReduced A →
        ∃ P : PtGammaSpace H,
          (∀ n, (P.obj n).space = A.obj n) ∧
          (∀ {m n} (f : GammaOpHom m n),
            HEq (P.map f).map (A.map f))) ∧
      (IsSpecial A →
        ∀ (x0 y0 : H.Map H.pt (A.obj 0)),
          (∃ P : PtGammaSpace H,
            (∀ n, (P.obj n).space = A.obj n) ∧
            (∀ n, HEq (P.obj n).base (H.comp x0 (A.map (zeroTo n))))) ∧
          (∀ n (u : H.pi0 H.pt),
            H.pi0_map (H.comp x0 (A.map (zeroTo n))) u =
            H.pi0_map (H.comp y0 (A.map (zeroTo n))) u)) ∧
      (IsSpecial A → ¬ IsSpecial (adjoinDisjointPt A))) ∧
    -- Part 2: Non-connective K-theory spectrum from connective Segal spectrum via Bott periodicity
    (∀ (L : LoopSystem) (E : PosOmegaSpectrum L) (_ : BottPeriodicityData L E),
      ∃ (ku_gp KU : OmegaSpectrum L),
        (∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.ofNat k)) (stablePi L KU (Int.ofNat k))) ∧
        (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j + 1)))
          (homotopySet L 0 (L.loop (E.level 1)))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j)))
          (homotopySet L 1 (L.loop (E.level 1)))) ∧
        (IsConnectivePosOmega L E →
          ∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.negSucc k)) Unit) ∧
        (∀ F : OmegaSpectrum L,
          (∀ m : Int, HasEquiv (stablePi L F m) (stablePi L F (m + 2))) →
          HasEquiv (stablePi L F (Int.ofNat 0)) (stablePi L ku_gp (Int.ofNat 0)) →
          HasEquiv (stablePi L F (Int.ofNat 1)) (stablePi L ku_gp (Int.ofNat 1)) →
          ∀ m : Int, HasEquiv (stablePi L F m) (stablePi L KU m)) ∧
        (∀ f : SpectrumMap L ku_gp KU,
          L.H.IsWE (f.levelMap 0).map →
          ∀ k : Nat, IsBijective (L.H.pi0_map (iterLoopMap L k (f.levelMap 0)).map))) ∧
    -- Part 3: Concrete non-degenerate realization
    (∃ (L : LoopSystem) (A : GammaSpace L.H) (E : PosOmegaSpectrum L)
       (_ : BottPeriodicityData L E) (KU : OmegaSpectrum L),
      IsReduced A ∧
      IsSpecial A ∧
      ¬ IsSpecial (adjoinDisjointPt A) ∧
      IsConnectivePosOmega L E ∧
      (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
      (∃ a b : stablePi L KU (-1), a ≠ b) ∧
      (∃ c d : stablePi L KU (-2), c ≠ d)) := by
  sorry

end OMA.S_mo_256732
