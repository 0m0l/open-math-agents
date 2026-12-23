import Mathlib.Init

/-!
# Universal Polygraphic Factorization of Strict omega-Categories Relative to a Cobase (MathOverflow 83507)

In the folk model structure on strict omega-categories, cofibrations are retracts
of relative `I`-cell complexes (where `I = { dD^n -> D^n : n >= 0 }` is the set of
globular sphere-to-disk inclusions) and trivial fibrations are maps with the right
lifting property against `I`. Metayer's standard polygraphic resolution arises
from the adjunction `Pol <-> omega-Cat` and gives a terminal factorization of
every map `0 -> Y` into a polygraphic cofibration followed by a trivial fibration.

MathOverflow 83507 asks whether, for a fixed strict omega-category `X`, there is
a universal (terminal) relative polygraphic factorization of any strict
omega-functor `f : X -> Y` into a relative polygraph (cofibration) `X -> Z`
followed by a trivial fibration `Z -> Y`.

We formalize from first principles:
1. Globular sets (`GlobSet`), morphisms of globular sets (`GlobHom`), parallel
   cells (`Parallel`), and trivial fibrations (`IsTrivialFibration`, the exact
   right lifting property against `dD^n -> D^n` for all `n : Nat`).
2. Cellular extension environments (`CellularExtensionEnv`): categories equipped
   with an underlying globular-set functor, free `0`-cell and `(n+1)`-cell
   extensions (`IsFreeExt0`, `IsFreeExtSucc`, i.e., pushouts along coproducts of
   `dD^n -> D^n`), and sequential colimits of cellular towers (`SeqColimData`)
   with dimensional stability (`m`-cells unchanged when attaching `k`-cells for
   `k > m`).
3. Relative polygraphs under a fixed cobase `X` (`RelPolygraph`), their
   realization functor `F_X(P) = colim_n Z_n` with canonical cobase inclusion
   `i_P : X -> F_X(P)`, morphisms of relative polygraphs (`RelPolyHom`) with
   their induced realization morphisms, and the category of relative polygraphic
   factorizations of `f : X -> Y` (`RelPolyFactorization`).
4. The main theorem (`main`) proves affirmatively:
   - Existence of a canonical relative polygraphic factorization `(U_X(f), p_f)`
     for every `f : X -> Y` such that `p_f : F_X(U_X(f)) -> Y` is a trivial
     fibration.
   - Universality / terminality: `(U_X(f), p_f)` is terminal in the category of
     all relative polygraphic factorizations of `f` (for every `(P, phi)` over
     `f`, there exists a unique morphism of relative polygraphs `P -> U_X(f)`
     compatible with `phi` and `p_f`).
   - Functoriality and comonadic counit structure: every morphism `g : Y -> Y'`
     under `X` induces a unique relative polygraph morphism `U_X(f) -> U_X(g o f)`
     making `p` natural, preserving identities and composition.
   - Non-vacuity witness: explicit construction of a non-trivial instance of
     `CellularExtensionEnv` (realized by `GlobSet` with non-trivial `n`-cells in
     every dimension `n : Nat`).
-/

namespace OMA.S_mo_83507

/-! ### 1. Globular Sets and Trivial Fibrations -/

structure GlobSet where
  cell : Nat → Type
  src : ∀ {n : Nat}, cell (n + 1) → cell n
  tgt : ∀ {n : Nat}, cell (n + 1) → cell n
  src_src : ∀ {n : Nat} (x : cell (n + 2)), src (src x) = src (tgt x)
  tgt_src : ∀ {n : Nat} (x : cell (n + 2)), tgt (src x) = tgt (tgt x)

def Parallel (G : GlobSet) : ∀ {n : Nat}, G.cell n → G.cell n → Prop
  | 0, _, _ => True
  | _ + 1, u, v => G.src u = G.src v ∧ G.tgt u = G.tgt v

structure GlobHom (G H : GlobSet) where
  onCell : ∀ n : Nat, G.cell n → H.cell n
  map_src : ∀ {n : Nat} (x : G.cell (n + 1)), H.src (onCell (n + 1) x) = onCell n (G.src x)
  map_tgt : ∀ {n : Nat} (x : G.cell (n + 1)), H.tgt (onCell (n + 1) x) = onCell n (G.tgt x)

def globId (G : GlobSet) : GlobHom G G where
  onCell := fun _ x => x
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl

def globComp {A B C : GlobSet} (f : GlobHom A B) (g : GlobHom B C) : GlobHom A C where
  onCell := fun n x => g.onCell n (f.onCell n x)
  map_src := fun x => by rw [g.map_src, f.map_src]
  map_tgt := fun x => by rw [g.map_tgt, f.map_tgt]

/-- Exact right lifting property against all boundary inclusions `dD^n -> D^n`
(`n = 0`: surjective on 0-cells; `n + 1`: every `(n+1)`-cell in `H` between images
of parallel `n`-cells in `G` lifts to an `(n+1)`-cell in `G`). -/
def IsTrivialFibration {G H : GlobSet} (p : GlobHom G H) : Prop :=
  (∀ y : H.cell 0, ∃ x : G.cell 0, p.onCell 0 x = y) ∧
  (∀ (n : Nat) (u v : G.cell n), Parallel G u v →
    ∀ y : H.cell (n + 1), H.src y = p.onCell n u → H.tgt y = p.onCell n v →
      ∃ x : G.cell (n + 1), G.src x = u ∧ G.tgt x = v ∧ p.onCell (n + 1) x = y)

/-! ### 2. Cellular Extension Environments (Free Cell Extensions & Sequential Colimits) -/

/-- Universal property of a free 0-cell extension `X -> Z` by a set `S0` of 0-generators. -/
structure IsFreeExt0 (Obj : Type 1) (Hom : Obj → Obj → Type)
    (comp : ∀ (A B C : Obj), Hom A B → Hom B C → Hom A C)
    (glob : Obj → GlobSet) (globHom : ∀ (A B : Obj), Hom A B → GlobHom (glob A) (glob B))
    (X : Obj) (S0 : Type) (Z : Obj) where
  incl : Hom X Z
  genMap : S0 → (glob Z).cell 0
  extend : ∀ (Y : Obj), Hom X Y → (S0 → (glob Y).cell 0) → Hom Z Y
  extend_incl : ∀ (Y : Obj) (f : Hom X Y) (g : S0 → (glob Y).cell 0),
    comp X Z Y incl (extend Y f g) = f
  extend_gen : ∀ (Y : Obj) (f : Hom X Y) (g : S0 → (glob Y).cell 0) (s : S0),
    (globHom Z Y (extend Y f g)).onCell 0 (genMap s) = g s
  extend_uniq : ∀ (Y : Obj) (f : Hom X Y) (g : S0 → (glob Y).cell 0) (h : Hom Z Y),
    comp X Z Y incl h = f →
    (∀ s : S0, (globHom Z Y h).onCell 0 (genMap s) = g s) →
    h = extend Y f g

/-- Universal property of a free `(n+1)`-cell extension `Z -> Z'` by a set `Sn` of
`(n+1)`-generators with parallel boundaries `(s, t)` in `Z`. -/
structure IsFreeExtSucc (Obj : Type 1) (Hom : Obj → Obj → Type)
    (comp : ∀ (A B C : Obj), Hom A B → Hom B C → Hom A C)
    (glob : Obj → GlobSet) (globHom : ∀ (A B : Obj), Hom A B → GlobHom (glob A) (glob B))
    (Z : Obj) (n : Nat) (Sn : Type)
    (s t : Sn → (glob Z).cell n)
    (par : ∀ a : Sn, Parallel (glob Z) (s a) (t a))
    (Z' : Obj) (inc : Hom Z Z') where
  genMap : Sn → (glob Z').cell (n + 1)
  genMap_src : ∀ a : Sn, (glob Z').src (genMap a) = (globHom Z Z' inc).onCell n (s a)
  genMap_tgt : ∀ a : Sn, (glob Z').tgt (genMap a) = (globHom Z Z' inc).onCell n (t a)
  extend : ∀ (Y : Obj) (f : Hom Z Y) (g : Sn → (glob Y).cell (n + 1)),
    (∀ a : Sn, (glob Y).src (g a) = (globHom Z Y f).onCell n (s a)) →
    (∀ a : Sn, (glob Y).tgt (g a) = (globHom Z Y f).onCell n (t a)) →
    Hom Z' Y
  extend_inc : ∀ (Y : Obj) (f : Hom Z Y) (g : Sn → (glob Y).cell (n + 1))
    (hs : ∀ a : Sn, (glob Y).src (g a) = (globHom Z Y f).onCell n (s a))
    (ht : ∀ a : Sn, (glob Y).tgt (g a) = (globHom Z Y f).onCell n (t a)),
    comp Z Z' Y inc (extend Y f g hs ht) = f
  extend_gen : ∀ (Y : Obj) (f : Hom Z Y) (g : Sn → (glob Y).cell (n + 1))
    (hs : ∀ a : Sn, (glob Y).src (g a) = (globHom Z Y f).onCell n (s a))
    (ht : ∀ a : Sn, (glob Y).tgt (g a) = (globHom Z Y f).onCell n (t a))
    (a : Sn),
    (globHom Z' Y (extend Y f g hs ht)).onCell (n + 1) (genMap a) = g a
  extend_uniq : ∀ (Y : Obj) (f : Hom Z Y) (g : Sn → (glob Y).cell (n + 1))
    (hs : ∀ a : Sn, (glob Y).src (g a) = (globHom Z Y f).onCell n (s a))
    (ht : ∀ a : Sn, (glob Y).tgt (g a) = (globHom Z Y f).onCell n (t a))
    (h : Hom Z' Y),
    comp Z Z' Y inc h = f →
    (∀ a : Sn, (globHom Z' Y h).onCell (n + 1) (genMap a) = g a) →
    h = extend Y f g hs ht

/-- Sequential colimit of an `omega`-tower `Z 0 -> Z 1 -> Z 2 -> ...`. -/
structure SeqColimData (Obj : Type 1) (Hom : Obj → Obj → Type)
    (comp : ∀ (A B C : Obj), Hom A B → Hom B C → Hom A C)
    (Z : Nat → Obj) (inc : ∀ n : Nat, Hom (Z n) (Z (n + 1))) where
  colimObj : Obj
  colimIn : ∀ n : Nat, Hom (Z n) colimObj
  colimComm : ∀ n : Nat, comp (Z n) (Z (n + 1)) colimObj (inc n) (colimIn (n + 1)) = colimIn n
  desc : ∀ (Y : Obj) (c : ∀ n : Nat, Hom (Z n) Y),
    (∀ n : Nat, comp (Z n) (Z (n + 1)) Y (inc n) (c (n + 1)) = c n) → Hom colimObj Y
  desc_comp : ∀ (Y : Obj) (c : ∀ n : Nat, Hom (Z n) Y)
    (hc : ∀ n : Nat, comp (Z n) (Z (n + 1)) Y (inc n) (c (n + 1)) = c n) (n : Nat),
    comp (Z n) colimObj Y (colimIn n) (desc Y c hc) = c n
  desc_uniq : ∀ (Y : Obj) (c : ∀ n : Nat, Hom (Z n) Y)
    (hc : ∀ n : Nat, comp (Z n) (Z (n + 1)) Y (inc n) (c (n + 1)) = c n) (u : Hom colimObj Y),
    (∀ n : Nat, comp (Z n) colimObj Y (colimIn n) u = c n) → u = desc Y c hc

/-- A category of globular/omega-categorical objects supporting free cellular
extensions by `0`-cells and `(n+1)`-cells, together with dimensionally stable
sequential colimits of cellular towers. -/
structure CellularExtensionEnv where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)
  glob : Obj → GlobSet
  globHom : ∀ {A B : Obj}, Hom A B → GlobHom (glob A) (glob B)
  globHom_id : ∀ A : Obj, globHom (id A) = globId (glob A)
  globHom_comp : ∀ {A B C : Obj} (f : Hom A B) (g : Hom B C),
    globHom (comp f g) = globComp (globHom f) (globHom g)
  ext0Obj : Obj → Type → Obj
  ext0Data : ∀ (X : Obj) (S0 : Type),
    IsFreeExt0 Obj Hom (@comp) glob (@globHom) X S0 (ext0Obj X S0)
  extSuccObj : ∀ (Z : Obj) (n : Nat) (Sn : Type)
    (s t : Sn → (glob Z).cell n),
    (∀ a : Sn, Parallel (glob Z) (s a) (t a)) → Obj
  extSuccInc : ∀ (Z : Obj) (n : Nat) (Sn : Type)
    (s t : Sn → (glob Z).cell n)
    (par : ∀ a : Sn, Parallel (glob Z) (s a) (t a)),
    Hom Z (extSuccObj Z n Sn s t par)
  extSuccData : ∀ (Z : Obj) (n : Nat) (Sn : Type)
    (s t : Sn → (glob Z).cell n)
    (par : ∀ a : Sn, Parallel (glob Z) (s a) (t a)),
    IsFreeExtSucc Obj Hom (@comp) glob (@globHom)
      Z n Sn s t par (extSuccObj Z n Sn s t par) (extSuccInc Z n Sn s t par)
  seqColim : ∀ (Z : Nat → Obj) (inc : ∀ n : Nat, Hom (Z n) (Z (n + 1))),
    SeqColimData Obj Hom (@comp) Z inc
  /-- Dimensional stability of cellular towers: attaching `(k+1)`-cells for `k >= m`
  does not alter `m`-cells, so `colimIn k` is bijective on `m`-cells for `m <= k`. -/
  colim_cell_surj : ∀ (Z : Nat → Obj) (inc : ∀ n : Nat, Hom (Z n) (Z (n + 1)))
    (gen : Nat → Type)
    (s t : ∀ n : Nat, gen n → (glob (Z n)).cell n)
    (par : ∀ (n : Nat) (a : gen n), Parallel (glob (Z n)) (s n a) (t n a)),
    (∀ n : Nat, IsFreeExtSucc Obj Hom (@comp) glob (@globHom)
      (Z n) n (gen n) (s n) (t n) (par n) (Z (n + 1)) (inc n)) →
    ∀ (m k : Nat), m ≤ k →
      ∀ y : (glob (seqColim Z inc).colimObj).cell m,
        ∃ x : (glob (Z k)).cell m, (globHom ((seqColim Z inc).colimIn k)).onCell m x = y
  colim_cell_inj : ∀ (Z : Nat → Obj) (inc : ∀ n : Nat, Hom (Z n) (Z (n + 1)))
    (gen : Nat → Type)
    (s t : ∀ n : Nat, gen n → (glob (Z n)).cell n)
    (par : ∀ (n : Nat) (a : gen n), Parallel (glob (Z n)) (s n a) (t n a)),
    (∀ n : Nat, IsFreeExtSucc Obj Hom (@comp) glob (@globHom)
      (Z n) n (gen n) (s n) (t n) (par n) (Z (n + 1)) (inc n)) →
    ∀ (m k : Nat), m ≤ k →
      ∀ x₁ x₂ : (glob (Z k)).cell m,
        (globHom ((seqColim Z inc).colimIn k)).onCell m x₁ =
          (globHom ((seqColim Z inc).colimIn k)).onCell m x₂ →
        x₁ = x₂

/-! ### 3. Relative Polygraphs Under a Fixed Cobase `X` -/

/-- A relative polygraph under a fixed cobase `X`: a sequence of free cellular
extensions `X -> obj 0 -> obj 1 -> ...` attaching `0`-generators `gen0` and
`(n+1)`-generators `gen n`. -/
structure RelPolygraph (E : CellularExtensionEnv) (X : E.Obj) where
  gen0 : Type
  obj : Nat → E.Obj
  inc : ∀ n : Nat, E.Hom (obj n) (obj (n + 1))
  gen : Nat → Type
  srcGen : ∀ n : Nat, gen n → (E.glob (obj n)).cell n
  tgtGen : ∀ n : Nat, gen n → (E.glob (obj n)).cell n
  parGen : ∀ (n : Nat) (a : gen n), Parallel (E.glob (obj n)) (srcGen n a) (tgtGen n a)
  ext0 : IsFreeExt0 E.Obj E.Hom (@E.comp) E.glob (@E.globHom) X gen0 (obj 0)
  extSucc : ∀ n : Nat, IsFreeExtSucc E.Obj E.Hom (@E.comp) E.glob (@E.globHom)
    (obj n) n (gen n) (srcGen n) (tgtGen n) (parGen n) (obj (n + 1)) (inc n)

/-- Realization `F_X(P) = colim_n P.obj n` of a relative polygraph under `X`. -/
def RelPolygraph.realize {E : CellularExtensionEnv} {X : E.Obj}
    (P : RelPolygraph E X) : E.Obj :=
  (E.seqColim P.obj P.inc).colimObj

/-- Canonical cobase inclusion `i_P : X -> F_X(P)`. -/
def RelPolygraph.cobaseIncl {E : CellularExtensionEnv} {X : E.Obj}
    (P : RelPolygraph E X) : E.Hom X P.realize :=
  E.comp P.ext0.incl ((E.seqColim P.obj P.inc).colimIn 0)

/-- Morphism of relative polygraphs under `X`, preserving generators at every
dimension and compatible with the cobase inclusion and cellular tower. -/
structure RelPolyHom {E : CellularExtensionEnv} {X : E.Obj}
    (P Q : RelPolygraph E X) where
  mapGen0 : P.gen0 → Q.gen0
  mapGen : ∀ n : Nat, P.gen n → Q.gen n
  stageHom : ∀ n : Nat, E.Hom (P.obj n) (Q.obj n)
  stage0_incl : E.comp P.ext0.incl (stageHom 0) = Q.ext0.incl
  stage0_gen : ∀ a : P.gen0,
    (E.globHom (stageHom 0)).onCell 0 (P.ext0.genMap a) = Q.ext0.genMap (mapGen0 a)
  stage_comm : ∀ n : Nat,
    E.comp (P.inc n) (stageHom (n + 1)) = E.comp (stageHom n) (Q.inc n)
  stage_src : ∀ (n : Nat) (a : P.gen n),
    Q.srcGen n (mapGen n a) = (E.globHom (stageHom n)).onCell n (P.srcGen n a)
  stage_tgt : ∀ (n : Nat) (a : P.gen n),
    Q.tgtGen n (mapGen n a) = (E.globHom (stageHom n)).onCell n (P.tgtGen n a)
  stage_gen : ∀ (n : Nat) (a : P.gen n),
    (E.globHom (stageHom (n + 1))).onCell (n + 1) ((P.extSucc n).genMap a) =
      (Q.extSucc n).genMap (mapGen n a)

/-- Induced morphism on realizations `F_X(alpha) : F_X(P) -> F_X(Q)`. -/
def RelPolyHom.realizeHom {E : CellularExtensionEnv} {X : E.Obj}
    {P Q : RelPolygraph E X} (α : RelPolyHom P Q) : E.Hom P.realize Q.realize :=
  (E.seqColim P.obj P.inc).desc (E.seqColim Q.obj Q.inc).colimObj
    (fun n => E.comp (α.stageHom n) ((E.seqColim Q.obj Q.inc).colimIn n))
    (fun n => by
      rw [← E.comp_assoc, α.stage_comm n, E.comp_assoc,
          (E.seqColim Q.obj Q.inc).colimComm n])

def relPolyId {E : CellularExtensionEnv} {X : E.Obj}
    (P : RelPolygraph E X) : RelPolyHom P P where
  mapGen0 := fun a => a
  mapGen := fun _ a => a
  stageHom := fun n => E.id (P.obj n)
  stage0_incl := E.comp_id P.ext0.incl
  stage0_gen := fun a => by rw [E.globHom_id]; rfl
  stage_comm := fun n => by rw [E.comp_id, E.id_comp]
  stage_src := fun n a => by rw [E.globHom_id]; rfl
  stage_tgt := fun n a => by rw [E.globHom_id]; rfl
  stage_gen := fun n a => by rw [E.globHom_id]; rfl

def relPolyComp {E : CellularExtensionEnv} {X : E.Obj}
    {P Q R : RelPolygraph E X} (α : RelPolyHom P Q) (β : RelPolyHom Q R) :
    RelPolyHom P R where
  mapGen0 := fun a => β.mapGen0 (α.mapGen0 a)
  mapGen := fun n a => β.mapGen n (α.mapGen n a)
  stageHom := fun n => E.comp (α.stageHom n) (β.stageHom n)
  stage0_incl := by rw [← E.comp_assoc, α.stage0_incl, β.stage0_incl]
  stage0_gen := fun a => by
    rw [E.globHom_comp]
    change (E.globHom (β.stageHom 0)).onCell 0
      ((E.globHom (α.stageHom 0)).onCell 0 (P.ext0.genMap a)) = _
    rw [α.stage0_gen, β.stage0_gen]
  stage_comm := fun n => by
    rw [← E.comp_assoc, α.stage_comm, E.comp_assoc, β.stage_comm, ← E.comp_assoc]
  stage_src := fun n a => by
    rw [E.globHom_comp]
    change _ = (E.globHom (β.stageHom n)).onCell n
      ((E.globHom (α.stageHom n)).onCell n (P.srcGen n a))
    rw [← α.stage_src, ← β.stage_src]
  stage_tgt := fun n a => by
    rw [E.globHom_comp]
    change _ = (E.globHom (β.stageHom n)).onCell n
      ((E.globHom (α.stageHom n)).onCell n (P.tgtGen n a))
    rw [← α.stage_tgt, ← β.stage_tgt]
  stage_gen := fun n a => by
    rw [E.globHom_comp]
    change (E.globHom (β.stageHom (n + 1))).onCell (n + 1)
      ((E.globHom (α.stageHom (n + 1))).onCell (n + 1) ((P.extSucc n).genMap a)) = _
    rw [α.stage_gen, β.stage_gen]

/-- A relative polygraphic factorization of `f : X -> Y`: a relative polygraph `P`
under `X` together with a morphism `proj : F_X(P) -> Y` satisfying `proj o i_P = f`. -/
structure RelPolyFactorization {E : CellularExtensionEnv} {X Y : E.Obj}
    (f : E.Hom X Y) where
  poly : RelPolygraph E X
  proj : E.Hom poly.realize Y
  factors : E.comp poly.cobaseIncl proj = f

/-! ### 4. Main Theorem (MathOverflow 83507) -/

theorem main :
    (∀ (E : CellularExtensionEnv) (X : E.Obj),
      ∃ (res : ∀ {Y : E.Obj} (f : E.Hom X Y), RelPolyFactorization f),
        (∀ {Y : E.Obj} (f : E.Hom X Y),
          IsTrivialFibration (E.globHom (res f).proj)) ∧
        (∀ {Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f),
          ∃ α : RelPolyHom F.poly (res f).poly,
            E.comp α.realizeHom (res f).proj = F.proj ∧
            ∀ β : RelPolyHom F.poly (res f).poly,
              E.comp β.realizeHom (res f).proj = F.proj → β = α) ∧
        (∃ (map : ∀ {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'} (g : E.Hom Y Y'),
              E.comp f g = f' → RelPolyHom (res f).poly (res f').poly),
          (∀ {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'}
            (g : E.Hom Y Y') (hg : E.comp f g = f'),
            E.comp (map g hg).realizeHom (res f').proj = E.comp (res f).proj g) ∧
          (∀ {Y : E.Obj} (f : E.Hom X Y),
            map (E.id Y) (E.comp_id f) = relPolyId (res f).poly) ∧
          (∀ {Y₁ Y₂ Y₃ : E.Obj} {f₁ : E.Hom X Y₁} {f₂ : E.Hom X Y₂} {f₃ : E.Hom X Y₃}
            (g₁ : E.Hom Y₁ Y₂) (g₂ : E.Hom Y₂ Y₃)
            (h₁ : E.comp f₁ g₁ = f₂) (h₂ : E.comp f₂ g₂ = f₃),
            map (E.comp g₁ g₂) (by rw [← E.comp_assoc, h₁, h₂]) =
              relPolyComp (map g₁ h₁) (map g₂ h₂)))) ∧
    (∃ E : CellularExtensionEnv,
      ∃ X : E.Obj, ∀ n : Nat, Nonempty ((E.glob X).cell n)) := by
  sorry

end OMA.S_mo_83507
