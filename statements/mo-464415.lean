import Mathlib.Logic.Basic

/-!
# Formalization of mo-464415: Does the Gray tensor product exhibit Gray as a monoidal Gray-category?

We formalize strict `ω`-categories (`StrictOmegaCat`), strict `ω`-functors (`OmegaFunctor`),
the walking arrow `𝕀`, the oriented lax Gray square `𝕀 ⊗_lax 𝕀`, and bi-closed monoidal
structures (`LaxGrayMonoidal`) on `StrictOmegaCat` whose tensor of `𝕀` with itself is the
oriented lax Gray square.

We formulate the four core results answering MathOverflow 464415:
1. **No symmetry on the lax Gray square**: There is no strict `ω`-functor `graySquare → graySquare`
   swapping the two boundary coordinates `(false, true) ↔ (true, false)` while fixing `(false, false)`
   and `(true, true)`.
2. **Not a Gray-enriched functor**: For any lax Gray bi-closed monoidal structure on strict
   `ω`-categories, the Gray tensor product cannot be enriched to a functor on the left internal
   hom `homL`, cannot be enriched to a functor on the right internal hom `homR`, and cannot be
   enriched to a Cartesian functor `homL × homL → homL`.
3. **Strict functor category is monoidal**: For every strict `ω`-category `C`, the underlying
   category `Fun(C, ω-Cat)` of strict `ω`-functors `C → ω-Cat` and strict natural transformations
   inherits a pointwise lax Gray tensor product making it a monoidal category.
4. **Lax functor category is not monoidal**: For `C = 𝕀`, neither the left-lax nor the right-lax
   functor category `Fun_lax(𝕀, ω-Cat)` admits a pointwise lax Gray tensor product.
-/

namespace OMA.S_mo_464415

/-- A globular set: a graded family of `n`-cells with source and target maps satisfying the
    globular identities. -/
structure GlobularSet where
  Cell : Nat → Type
  src : ∀ (n : Nat), Cell (n + 1) → Cell n
  tgt : ∀ (n : Nat), Cell (n + 1) → Cell n
  src_src : ∀ (n : Nat) (x : Cell (n + 2)), src n (src (n + 1) x) = src n (tgt (n + 1) x)
  tgt_src : ∀ (n : Nat) (x : Cell (n + 2)), tgt n (src (n + 1) x) = tgt n (tgt (n + 1) x)

/-- Iterated source map from `n`-cells down to `k`-cells (`k ≤ n`). -/
def GlobularSet.iterSrc (G : GlobularSet) : ∀ (n k : Nat), k ≤ n → G.Cell n → G.Cell k
  | 0, 0, _, x => x
  | 0, _ + 1, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, k, h, x =>
    if hk : k = n + 1 then hk ▸ x
    else G.iterSrc n k (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)) (G.src n x)

/-- Iterated target map from `n`-cells down to `k`-cells (`k ≤ n`). -/
def GlobularSet.iterTgt (G : GlobularSet) : ∀ (n k : Nat), k ≤ n → G.Cell n → G.Cell k
  | 0, 0, _, x => x
  | 0, _ + 1, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, k, h, x =>
    if hk : k = n + 1 then hk ▸ x
    else G.iterTgt n k (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)) (G.tgt n x)

/-- A strict `ω`-category: a globular set equipped with identity cells and `k`-compositions
    for all `k < n`, satisfying globularity, unit laws, associativity, and strict interchange. -/
structure StrictOmegaCat extends GlobularSet where
  idCell : ∀ (n : Nat), Cell n → Cell (n + 1)
  src_id : ∀ (n : Nat) (x : Cell n), src n (idCell n x) = x
  tgt_id : ∀ (n : Nat) (x : Cell n), tgt n (idCell n x) = x
  comp : ∀ (n k : Nat) (hkn : k < n) (y x : Cell n),
    toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y → Cell n
  comp_src_eq : ∀ (n : Nat) (y x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) x =
      toGlobularSet.iterSrc (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) y),
    src n (comp (n + 1) n (Nat.lt_succ_self n) y x h) = src n x
  comp_tgt_eq : ∀ (n : Nat) (y x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) x =
      toGlobularSet.iterSrc (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) y),
    tgt n (comp (n + 1) n (Nat.lt_succ_self n) y x h) = tgt n y
  comp_src_lt : ∀ (n k : Nat) (hkn : k < n) (y x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) k (Nat.le_of_lt (Nat.lt_succ_of_lt hkn)) x =
      toGlobularSet.iterSrc (n + 1) k (Nat.le_of_lt (Nat.lt_succ_of_lt hkn)) y)
    (hs : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (src n x) =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (src n y)),
    src n (comp (n + 1) k (Nat.lt_succ_of_lt hkn) y x h) = comp n k hkn (src n y) (src n x) hs
  comp_tgt_lt : ∀ (n k : Nat) (hkn : k < n) (y x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) k (Nat.le_of_lt (Nat.lt_succ_of_lt hkn)) x =
      toGlobularSet.iterSrc (n + 1) k (Nat.le_of_lt (Nat.lt_succ_of_lt hkn)) y)
    (ht : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (tgt n x) =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (tgt n y)),
    tgt n (comp (n + 1) k (Nat.lt_succ_of_lt hkn) y x h) = comp n k hkn (tgt n y) (tgt n x) ht
  comp_id_left : ∀ (n : Nat) (x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) x =
      toGlobularSet.iterSrc (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) (idCell n (tgt n x))),
    comp (n + 1) n (Nat.lt_succ_self n) (idCell n (tgt n x)) x h = x
  comp_id_right : ∀ (n : Nat) (x : Cell (n + 1))
    (h : toGlobularSet.iterTgt (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) (idCell n (src n x)) =
      toGlobularSet.iterSrc (n + 1) n (Nat.le_of_lt (Nat.lt_succ_self n)) x),
    comp (n + 1) n (Nat.lt_succ_self n) x (idCell n (src n x)) h = x
  comp_assoc : ∀ (n k : Nat) (hkn : k < n) (z y x : Cell n)
    (hxy : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y)
    (hyz : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) y =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) z)
    (h1 : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (comp n k hkn y x hxy) =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) z)
    (h2 : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (comp n k hkn z y hyz)),
    comp n k hkn z (comp n k hkn y x hxy) h1 = comp n k hkn (comp n k hkn z y hyz) x h2
  interchange : ∀ (n j k : Nat) (hjk : j < k) (hkn : k < n) (w z y x : Cell n)
    (hxy : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y)
    (hzw : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) z =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) w)
    (hxz : toGlobularSet.iterTgt n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) x =
      toGlobularSet.iterSrc n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) z)
    (hyw : toGlobularSet.iterTgt n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) y =
      toGlobularSet.iterSrc n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) w)
    (hl : toGlobularSet.iterTgt n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) (comp n k hkn y x hxy) =
      toGlobularSet.iterSrc n j (Nat.le_of_lt (Nat.lt_trans hjk hkn)) (comp n k hkn w z hzw))
    (hr : toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (comp n j (Nat.lt_trans hjk hkn) z x hxz) =
      toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (comp n j (Nat.lt_trans hjk hkn) w y hyw)),
    comp n j (Nat.lt_trans hjk hkn) (comp n k hkn w z hzw) (comp n k hkn y x hxy) hl =
      comp n k hkn (comp n j (Nat.lt_trans hjk hkn) w y hyw)
        (comp n j (Nat.lt_trans hjk hkn) z x hxz) hr

/-- A strict `ω`-functor between strict `ω`-categories. -/
structure OmegaFunctor (A B : StrictOmegaCat) where
  mapCell : ∀ (n : Nat), A.Cell n → B.Cell n
  map_src : ∀ (n : Nat) (x : A.Cell (n + 1)), mapCell n (A.src n x) = B.src n (mapCell (n + 1) x)
  map_tgt : ∀ (n : Nat) (x : A.Cell (n + 1)), mapCell n (A.tgt n x) = B.tgt n (mapCell (n + 1) x)
  map_id : ∀ (n : Nat) (x : A.Cell n), mapCell (n + 1) (A.idCell n x) = B.idCell n (mapCell n x)
  map_comp : ∀ (n k : Nat) (hkn : k < n) (y x : A.Cell n)
    (h : A.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x =
      A.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y)
    (h' : B.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (mapCell n x) =
      B.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (mapCell n y)),
    mapCell n (A.comp n k hkn y x h) = B.comp n k hkn (mapCell n y) (mapCell n x) h'

/-- Identity strict `ω`-functor. -/
def omegaId (A : StrictOmegaCat) : OmegaFunctor A A where
  mapCell _ x := x
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl

/-- Composition of strict `ω`-functors. -/
def omegaComp {A B C : StrictOmegaCat} (G : OmegaFunctor B C) (F : OmegaFunctor A B) :
    OmegaFunctor A C where
  mapCell n x := G.mapCell n (F.mapCell n x)
  map_src n x := by rw [F.map_src n, G.map_src n]
  map_tgt n x := by rw [F.map_tgt n, G.map_tgt n]
  map_id n x := by rw [F.map_id n, G.map_id n]
  map_comp n k hkn y x h h' := by
    have hB : B.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (F.mapCell n x) =
        B.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (F.mapCell n y) := by
      have hsrc : ∀ (m k : Nat) (hkm : k ≤ m) (z : A.Cell m),
          F.mapCell k (A.toGlobularSet.iterSrc m k hkm z) =
            B.toGlobularSet.iterSrc m k hkm (F.mapCell m z) := by
        intro m
        induction m with
        | zero =>
          intro k hkm z
          cases k with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
        | succ m ih =>
          intro k hkm z
          dsimp only [GlobularSet.iterSrc]
          by_cases hk : k = m + 1
          · subst hk; rw [dif_pos rfl, dif_pos rfl]
          · rw [dif_neg hk, dif_neg hk, ih, F.map_src]
      have htgt : ∀ (m k : Nat) (hkm : k ≤ m) (z : A.Cell m),
          F.mapCell k (A.toGlobularSet.iterTgt m k hkm z) =
            B.toGlobularSet.iterTgt m k hkm (F.mapCell m z) := by
        intro m
        induction m with
        | zero =>
          intro k hkm z
          cases k with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
        | succ m ih =>
          intro k hkm z
          dsimp only [GlobularSet.iterTgt]
          by_cases hk : k = m + 1
          · subst hk; rw [dif_pos rfl, dif_pos rfl]
          · rw [dif_neg hk, dif_neg hk, ih, F.map_tgt]
      rw [← htgt, ← hsrc, h]
    rw [F.map_comp n k hkn y x h hB, G.map_comp n k hkn (F.mapCell n y) (F.mapCell n x) hB h']

/-- An isomorphism in the category of strict `ω`-categories. -/
structure OmegaIso (A B : StrictOmegaCat) where
  toFun : OmegaFunctor A B
  invFun : OmegaFunctor B A
  left_inv : omegaComp invFun toFun = omegaId A
  right_inv : omegaComp toFun invFun = omegaId B

/-- The terminal strict `ω`-category `1`. -/
def terminalOmegaCat : StrictOmegaCat where
  Cell _ := PUnit
  src _ _ := PUnit.unit
  tgt _ _ := PUnit.unit
  src_src _ _ := rfl
  tgt_src _ _ := rfl
  idCell _ _ := PUnit.unit
  src_id _ _ := rfl
  tgt_id _ _ := rfl
  comp _ _ _ _ _ _ := PUnit.unit
  comp_src_eq _ _ _ _ := rfl
  comp_tgt_eq _ _ _ _ := rfl
  comp_src_lt _ _ _ _ _ _ _ := rfl
  comp_tgt_lt _ _ _ _ _ _ _ := rfl
  comp_id_left _ _ _ := rfl
  comp_id_right _ _ _ := rfl
  comp_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- The 1-cells of the walking arrow `𝕀 = (false → true)`. -/
inductive Arrow1 : Type where
  | id0 : Arrow1
  | id1 : Arrow1
  | arr : Arrow1
  deriving DecidableEq

/-- Source of a 1-cell in `𝕀`. -/
def arrow1Src : Arrow1 → Bool
  | .id0 => false
  | .id1 => true
  | .arr => false

/-- Target of a 1-cell in `𝕀`. -/
def arrow1Tgt : Arrow1 → Bool
  | .id0 => false
  | .id1 => true
  | .arr => true

/-- Identity 1-cell in `𝕀`. -/
def arrow1Id : Bool → Arrow1
  | false => .id0
  | true => .id1

/-- Composition of 1-cells in `𝕀`. -/
def arrow1Comp (y x : Arrow1) : Arrow1 :=
  match y, x with
  | .id0, .id0 => .id0
  | .id1, .id1 => .id1
  | .id1, .arr => .arr
  | .arr, .id0 => .arr
  | _, _ => .id0

/-- The walking arrow `𝕀` as a strict `ω`-category (with only identity cells in dimensions `≥ 2`). -/
def walkingArrow : StrictOmegaCat where
  Cell
    | 0 => Bool
    | _ + 1 => Arrow1
  src
    | 0, x => arrow1Src x
    | _ + 1, x => x
  tgt
    | 0, x => arrow1Tgt x
    | _ + 1, x => x
  src_src
    | 0, _ => rfl
    | _ + 1, _ => rfl
  tgt_src
    | 0, _ => rfl
    | _ + 1, _ => rfl
  idCell
    | 0, b => arrow1Id b
    | _ + 1, x => x
  src_id
    | 0, false => rfl
    | 0, true => rfl
    | _ + 1, _ => rfl
  tgt_id
    | 0, false => rfl
    | 0, true => rfl
    | _ + 1, _ => rfl
  comp
    | _ + 1, 0, _, y, x, _ => arrow1Comp y x
    | _ + 1, _ + 1, _, y, _, _ => y
  comp_src_eq
    | 0, y, x, h => by
      cases y <;> cases x <;> first | rfl | solve | (exfalso; cases h)
    | _ + 1, y, x, h => by
      dsimp only [GlobularSet.iterSrc, GlobularSet.iterTgt] at h
      rw [dif_neg (Nat.ne_of_lt (Nat.lt_succ_self _)), dif_neg (Nat.ne_of_lt (Nat.lt_succ_self _))] at h
      rw [dif_pos rfl, dif_pos rfl] at h
      exact h.symm
  comp_tgt_eq
    | 0, y, x, h => by
      cases y <;> cases x <;> first | rfl | solve | (exfalso; cases h)
    | _ + 1, _, _, _ => rfl
  comp_src_lt
    | _ + 1, 0, _, _, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _, _, _ => rfl
  comp_tgt_lt
    | _ + 1, 0, _, _, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _, _, _ => rfl
  comp_id_left
    | 0, x, _ => by cases x <;> rfl
    | _ + 1, _, _ => rfl
  comp_id_right
    | 0, x, _ => by cases x <;> rfl
    | _ + 1, _, _ => rfl
  comp_assoc
    | m + 1, 0, _, z, y, x, hxy, hyz, _, _ => by
      have hT : ∀ (k : Nat) (a : Arrow1),
          ({ Cell := fun | 0 => Bool | _ + 1 => Arrow1
             src := fun | 0, x => arrow1Src x | _ + 1, x => x
             tgt := fun | 0, x => arrow1Tgt x | _ + 1, x => x
             src_src := fun | 0, _ => rfl | _ + 1, _ => rfl
             tgt_src := fun | 0, _ => rfl | _ + 1, _ => rfl } : GlobularSet).iterTgt
            (k + 1) 0 (Nat.zero_le (k + 1)) a = arrow1Tgt a := by
        intro k a; induction k with | zero => rfl | succ k ih => exact ih
      have hS : ∀ (k : Nat) (a : Arrow1),
          ({ Cell := fun | 0 => Bool | _ + 1 => Arrow1
             src := fun | 0, x => arrow1Src x | _ + 1, x => x
             tgt := fun | 0, x => arrow1Tgt x | _ + 1, x => x
             src_src := fun | 0, _ => rfl | _ + 1, _ => rfl
             tgt_src := fun | 0, _ => rfl | _ + 1, _ => rfl } : GlobularSet).iterSrc
            (k + 1) 0 (Nat.zero_le (k + 1)) a = arrow1Src a := by
        intro k a; induction k with | zero => rfl | succ k ih => exact ih
      rw [hT m, hS m] at hxy hyz
      cases x <;> cases y <;> first | solve | (exfalso; cases hxy) | (cases z <;> rfl)
    | _ + 1, _ + 1, _, _, _, _, _, _, _, _ => rfl
  interchange
    | _ + 1, 0, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | _ + 1, _ + 1, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _ => rfl

/-- The two endpoint functors `0, 1 : 1 → 𝕀`. -/
def ptArrow (b : Bool) : OmegaFunctor terminalOmegaCat walkingArrow where
  mapCell
    | 0, _ => b
    | _ + 1, _ => arrow1Id b
  map_src
    | 0, _ => by cases b <;> rfl
    | _ + 1, _ => rfl
  map_tgt
    | 0, _ => by cases b <;> rfl
    | _ + 1, _ => rfl
  map_id
    | 0, _ => rfl
    | _ + 1, _ => rfl
  map_comp
    | _ + 1, 0, _, _, _, _, _ => by cases b <;> rfl
    | _ + 1, _ + 1, _, _, _, _, _ => rfl

/-- The 0-cells (vertices) of the oriented lax Gray square `𝕀 ⊗_lax 𝕀`. -/
inductive Square0 : Type where
  | v00 : Square0
  | v10 : Square0
  | v01 : Square0
  | v11 : Square0
  deriving DecidableEq

/-- Coordinate indexing of the 4 vertices of `graySquare`. -/
def sqVertex : Bool → Bool → Square0
  | false, false => .v00
  | true, false => .v10
  | false, true => .v01
  | true, true => .v11

/-- The 1-cells of the oriented lax Gray square `𝕀 ⊗_lax 𝕀`:
    identities, the 4 boundary edges, and the two distinct boundary paths `pathTop` and `pathBot`. -/
inductive Square1 : Type where
  | id00 : Square1
  | id10 : Square1
  | id01 : Square1
  | id11 : Square1
  | e0 : Square1
  | e1 : Square1
  | f0 : Square1
  | f1 : Square1
  | pathTop : Square1
  | pathBot : Square1
  deriving DecidableEq

/-- Source of a 1-cell in `graySquare`. -/
def sq1Src : Square1 → Square0
  | .id00 => .v00
  | .id10 => .v10
  | .id01 => .v01
  | .id11 => .v11
  | .e0 => .v00
  | .e1 => .v01
  | .f0 => .v00
  | .f1 => .v10
  | .pathTop => .v00
  | .pathBot => .v00

/-- Target of a 1-cell in `graySquare`. -/
def sq1Tgt : Square1 → Square0
  | .id00 => .v00
  | .id10 => .v10
  | .id01 => .v01
  | .id11 => .v11
  | .e0 => .v10
  | .e1 => .v11
  | .f0 => .v01
  | .f1 => .v11
  | .pathTop => .v11
  | .pathBot => .v11

/-- Identity 1-cell of a vertex in `graySquare`. -/
def sq1Id : Square0 → Square1
  | .v00 => .id00
  | .v10 => .id10
  | .v01 => .id01
  | .v11 => .id11

/-- Composition of 1-cells in `graySquare`: `e1 ∘ f0 = pathTop` and `f1 ∘ e0 = pathBot`. -/
def sq1Comp (y x : Square1) : Square1 :=
  match y, x with
  | .id00, .id00 => .id00
  | .id10, .id10 => .id10
  | .id01, .id01 => .id01
  | .id11, .id11 => .id11
  | .id10, .e0 => .e0
  | .e0, .id00 => .e0
  | .id11, .e1 => .e1
  | .e1, .id01 => .e1
  | .id01, .f0 => .f0
  | .f0, .id00 => .f0
  | .id11, .f1 => .f1
  | .f1, .id10 => .f1
  | .e1, .f0 => .pathTop
  | .f1, .e0 => .pathBot
  | .id11, .pathTop => .pathTop
  | .pathTop, .id00 => .pathTop
  | .id11, .pathBot => .pathBot
  | .pathBot, .id00 => .pathBot
  | _, _ => .id00

/-- The 2-cells of `graySquare`: identity 2-cells plus the unique non-identity lax 2-cell
    `alpha : pathTop ⇒ pathBot`. -/
inductive Square2 : Type where
  | id2 : Square1 → Square2
  | alpha : Square2
  deriving DecidableEq

/-- Source 1-cell of a 2-cell in `graySquare`. -/
def sq2Src : Square2 → Square1
  | .id2 f => f
  | .alpha => .pathTop

/-- Target 1-cell of a 2-cell in `graySquare`. -/
def sq2Tgt : Square2 → Square1
  | .id2 f => f
  | .alpha => .pathBot

/-- Horizontal (`0`-cell) composition of 2-cells in `graySquare`. -/
def sq2Comp0 (y x : Square2) : Square2 :=
  match y, x with
  | .id2 g, .id2 f => .id2 (sq1Comp g f)
  | .alpha, .id2 .id00 => .alpha
  | .id2 .id11, .alpha => .alpha
  | _, _ => .id2 .id00

/-- Vertical (`1`-cell) composition of 2-cells in `graySquare`. -/
def sq2Comp1 (y x : Square2) : Square2 :=
  match y, x with
  | .id2 _, x => x
  | y, .id2 _ => y
  | .alpha, .alpha => .alpha

/-- Underlying globular set of `graySquare`. -/
def graySquareGlob : GlobularSet where
  Cell
    | 0 => Square0
    | 1 => Square1
    | _ + 2 => Square2
  src
    | 0, x => sq1Src x
    | 1, x => sq2Src x
    | _ + 2, x => x
  tgt
    | 0, x => sq1Tgt x
    | 1, x => sq2Tgt x
    | _ + 2, x => x
  src_src
    | 0, x => by cases x <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  tgt_src
    | 0, x => by cases x <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Composition operation of `graySquare`. -/
def graySquareComp : ∀ (n k : Nat), k < n → graySquareGlob.Cell n → graySquareGlob.Cell n →
    graySquareGlob.Cell n
  | 1, 0, _, y, x => sq1Comp y x
  | _ + 2, 0, _, y, x => sq2Comp0 y x
  | _ + 2, 1, _, y, x => sq2Comp1 y x
  | _ + 2, _ + 2, _, y, _ => y

/-- The oriented lax Gray square `𝕀 ⊗_lax 𝕀` as a strict `ω`-category. -/
def graySquare : StrictOmegaCat where
  toGlobularSet := graySquareGlob
  idCell
    | 0, v => sq1Id v
    | 1, f => .id2 f
    | _ + 2, x => x
  src_id
    | 0, v => by cases v <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  tgt_id
    | 0, v => by cases v <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  comp n k hkn y x _ := graySquareComp n k hkn y x
  comp_src_eq
    | 0, y, x, h => by
      change sq1Tgt x = sq1Src y at h
      cases y <;> cases x <;> first | rfl | solve | (exfalso; cases h)
    | 1, y, x, h => by
      change sq2Tgt x = sq2Src y at h
      cases y with
      | id2 _ => rfl
      | alpha =>
        cases x with
        | id2 _ => exact h.symm
        | alpha => solve | (exfalso; cases h)
    | _ + 2, y, x, h => by
      dsimp only [GlobularSet.iterSrc, GlobularSet.iterTgt] at h
      rw [dif_neg (Nat.ne_of_lt (Nat.lt_succ_self _)), dif_neg (Nat.ne_of_lt (Nat.lt_succ_self _))] at h
      rw [dif_pos rfl, dif_pos rfl] at h
      exact h.symm
  comp_tgt_eq
    | 0, y, x, h => by
      change sq1Tgt x = sq1Src y at h
      cases y <;> cases x <;> first | rfl | solve | (exfalso; cases h)
    | 1, y, x, h => by
      change sq2Tgt x = sq2Src y at h
      cases y with
      | id2 _ => exact h
      | alpha =>
        cases x with
        | id2 _ => rfl
        | alpha => solve | (exfalso; cases h)
    | _ + 2, _, _, _ => rfl
  comp_src_lt
    | 1, 0, _, y, x, h, _ => by
      change sq1Tgt (sq2Tgt x) = sq1Src (sq2Src y) at h
      cases y with
      | id2 g =>
        cases x with
        | id2 _ => rfl
        | alpha => cases g <;> rfl
      | alpha =>
        cases x with
        | id2 f => cases f <;> rfl
        | alpha => solve | (exfalso; cases h)
    | _ + 2, 0, _, _, _, _, _ => rfl
    | _ + 2, 1, _, _, _, _, _ => rfl
    | _ + 2, _ + 2, _, _, _, _, _ => rfl
  comp_tgt_lt
    | 1, 0, _, y, x, h, _ => by
      change sq1Tgt (sq2Tgt x) = sq1Src (sq2Src y) at h
      cases y with
      | id2 g =>
        cases x with
        | id2 _ => rfl
        | alpha => cases g <;> rfl
      | alpha =>
        cases x with
        | id2 f => cases f <;> rfl
        | alpha => solve | (exfalso; cases h)
    | _ + 2, 0, _, _, _, _, _ => rfl
    | _ + 2, 1, _, _, _, _, _ => rfl
    | _ + 2, _ + 2, _, _, _, _, _ => rfl
  comp_id_left
    | 0, x, _ => by cases x <;> rfl
    | 1, x, _ => by cases x <;> rfl
    | _ + 2, _, _ => rfl
  comp_id_right
    | 0, x, _ => by cases x <;> rfl
    | 1, x, _ => by cases x <;> rfl
    | _ + 2, _, _ => rfl
  comp_assoc := fun n k hkn => by
    match n with
    | 0 => exact False.elim (Nat.not_lt_zero _ hkn)
    | 1 =>
      match k with
      | 0 =>
        intro z y x hxy hyz _ _
        change sq1Tgt x = sq1Src y at hxy
        change sq1Tgt y = sq1Src z at hyz
        cases x <;> cases y <;>
          first | solve | (exfalso; cases hxy) | (cases z <;> rfl)
      | _ + 1 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hkn))
    | m + 2 =>
      match k with
      | 0 =>
        intro z y x hxy hyz _ _
        have hT : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterTgt (r + 2) 0 (Nat.zero_le (r + 2)) a = sq1Tgt (sq2Tgt a) := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        have hS : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterSrc (r + 2) 0 (Nat.zero_le (r + 2)) a = sq1Src (sq2Src a) := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        rw [hT m, hS m] at hxy hyz
        cases z with
        | id2 c =>
          cases y with
          | id2 b =>
            cases x with
            | id2 a =>
              have h1 : sq1Comp c (sq1Comp b a) = sq1Comp (sq1Comp c b) a := by
                cases a <;> cases b <;>
                  first | solve | (exfalso; cases hxy) | (cases c <;> rfl)
              exact congrArg Square2.id2 h1
            | alpha =>
              cases b <;> first | solve | (exfalso; cases hxy) | (cases c <;> rfl)
          | alpha =>
            cases x with
            | id2 a =>
              cases a <;> first | solve | (exfalso; cases hxy) | (cases c <;> rfl)
            | alpha => solve | (exfalso; cases hxy)
        | alpha =>
          cases y with
          | id2 b =>
            cases x with
            | id2 a =>
              cases a <;> cases b <;> first | rfl | solve | (exfalso; cases hxy)
            | alpha =>
              cases b <;> first | rfl | solve | (exfalso; cases hxy)
          | alpha => solve | (exfalso; cases hyz)
      | 1 =>
        intro z y x hxy hyz _ _
        have hT : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterTgt (r + 2) 1 (Nat.succ_le_succ (Nat.zero_le (r + 1))) a = sq2Tgt a := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        have hS : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterSrc (r + 2) 1 (Nat.succ_le_succ (Nat.zero_le (r + 1))) a = sq2Src a := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        rw [hT m, hS m] at hxy hyz
        cases z <;> cases y <;> cases x <;>
          rfl
      | _ + 2 => intro _ _ _ _ _ _ _; rfl
  interchange := fun n j k hjk hkn => by
    match n with
    | 0 => exact False.elim (Nat.not_lt_zero _ hkn)
    | 1 =>
      match k with
      | 0 => exact False.elim (Nat.not_lt_zero _ hjk)
      | _ + 1 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hkn))
    | m + 2 =>
      match j, k with
      | 0, 0 => exact False.elim (Nat.not_lt_zero _ hjk)
      | 0, 1 =>
        intro w z y x hxy hzw hxz hyw _ _
        have hT1 : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterTgt (r + 2) 1 (Nat.succ_le_succ (Nat.zero_le (r + 1))) a = sq2Tgt a := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        have hS1 : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterSrc (r + 2) 1 (Nat.succ_le_succ (Nat.zero_le (r + 1))) a = sq2Src a := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        have hT0 : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterTgt (r + 2) 0 (Nat.zero_le (r + 2)) a = sq1Tgt (sq2Tgt a) := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        have hS0 : ∀ (r : Nat) (a : graySquareGlob.Cell (r + 2)),
            graySquareGlob.iterSrc (r + 2) 0 (Nat.zero_le (r + 2)) a = sq1Src (sq2Src a) := by
          intro r; induction r with | zero => intro _; rfl | succ r ih => intro a; exact ih a
        rw [hT1 m, hS1 m] at hxy hzw
        rw [hT0 m, hS0 m] at hxz hyw
        cases w with
        | id2 d =>
          cases z with
          | id2 c =>
            cases y with
            | id2 b =>
              cases x with
              | id2 _ => rfl
              | alpha =>
                cases c <;>
                  first | solve | (exfalso; cases hxz) | (cases d <;> rfl)
            | alpha =>
              cases x with
              | id2 _ =>
                cases d <;>
                  first | solve | (exfalso; cases hyw) | (cases c <;> first | rfl | solve | (exfalso; cases hzw))
              | alpha => solve | (exfalso; cases hxy)
          | alpha =>
            cases y with
            | id2 b =>
              cases x with
              | id2 a =>
                cases a <;>
                  first | solve | (exfalso; cases hxz) | (cases b <;> rfl)
              | alpha => solve | (exfalso; cases hxz)
            | alpha => cases d <;> first | solve | (exfalso; cases hzw) | solve | (exfalso; cases hyw)
        | alpha =>
          cases z with
          | id2 c =>
            cases y with
            | id2 b =>
              cases x with
              | id2 a =>
                cases b <;>
                  first | solve | (exfalso; cases hyw) | (cases a <;> first | rfl | solve | (exfalso; cases hxy))
              | alpha => cases c <;> first | solve | (exfalso; cases hxz) | solve | (exfalso; cases hzw)
            | alpha => solve | (exfalso; cases hyw)
          | alpha => solve | (exfalso; cases hzw)
      | 0, _ + 2 => intro _ _ _ _ _ _ _ _ _ _; rfl
      | _ + 1, 0 => exact False.elim (Nat.not_lt_zero _ hjk)
      | _ + 1, 1 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hjk))
      | 1, _ + 2 => intro _ _ _ _ _ _ _ _ _ _; rfl
      | _ + 2, _ + 2 => intro _ _ _ _ _ _ _ _ _ _; rfl

/-- Cartesian product of two strict `ω`-categories. -/
def prodOmegaCat (A B : StrictOmegaCat) : StrictOmegaCat where
  Cell m := A.Cell m × B.Cell m
  src n x := (A.src n x.1, B.src n x.2)
  tgt n x := (A.tgt n x.1, B.tgt n x.2)
  src_src n x := Prod.ext (A.src_src n x.1) (B.src_src n x.2)
  tgt_src n x := Prod.ext (A.tgt_src n x.1) (B.tgt_src n x.2)
  idCell n x := (A.idCell n x.1, B.idCell n x.2)
  src_id n x := Prod.ext (A.src_id n x.1) (B.src_id n x.2)
  tgt_id n x := Prod.ext (A.tgt_id n x.1) (B.tgt_id n x.2)
  comp n k hkn y x h :=
    have hS : ∀ (m : Nat) (hkm : k ≤ m) (p : A.Cell m × B.Cell m),
        ({ Cell := fun r => A.Cell r × B.Cell r
           src := fun r u => (A.src r u.1, B.src r u.2)
           tgt := fun r u => (A.tgt r u.1, B.tgt r u.2)
           src_src := fun r u => Prod.ext (A.src_src r u.1) (B.src_src r u.2)
           tgt_src := fun r u => Prod.ext (A.tgt_src r u.1) (B.tgt_src r u.2) } : GlobularSet).iterSrc
          m k hkm p = (A.toGlobularSet.iterSrc m k hkm p.1, B.toGlobularSet.iterSrc m k hkm p.2) := by
      intro m
      induction m with
      | zero =>
        intro hkm p
        cases k with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
      | succ m ih =>
        intro hkm p
        dsimp only [GlobularSet.iterSrc]
        by_cases hk : k = m + 1
        · subst hk; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]
    have hT : ∀ (m : Nat) (hkm : k ≤ m) (p : A.Cell m × B.Cell m),
        ({ Cell := fun r => A.Cell r × B.Cell r
           src := fun r u => (A.src r u.1, B.src r u.2)
           tgt := fun r u => (A.tgt r u.1, B.tgt r u.2)
           src_src := fun r u => Prod.ext (A.src_src r u.1) (B.src_src r u.2)
           tgt_src := fun r u => Prod.ext (A.tgt_src r u.1) (B.tgt_src r u.2) } : GlobularSet).iterTgt
          m k hkm p = (A.toGlobularSet.iterTgt m k hkm p.1, B.toGlobularSet.iterTgt m k hkm p.2) := by
      intro m
      induction m with
      | zero =>
        intro hkm p
        cases k with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
      | succ m ih =>
        intro hkm p
        dsimp only [GlobularSet.iterTgt]
        by_cases hk : k = m + 1
        · subst hk; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]
    have h'' : (A.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x.1,
        B.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) x.2) =
        (A.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y.1,
        B.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) y.2) :=
      (hT n (Nat.le_of_lt hkn) x).symm.trans (h.trans (hS n (Nat.le_of_lt hkn) y))
    (A.comp n k hkn y.1 x.1 (congrArg Prod.fst h''), B.comp n k hkn y.2 x.2 (congrArg Prod.snd h''))
  comp_src_eq n y x _ := Prod.ext (A.comp_src_eq n y.1 x.1 _) (B.comp_src_eq n y.2 x.2 _)
  comp_tgt_eq n y x _ := Prod.ext (A.comp_tgt_eq n y.1 x.1 _) (B.comp_tgt_eq n y.2 x.2 _)
  comp_src_lt n k hkn y x _ _ :=
    Prod.ext (A.comp_src_lt n k hkn y.1 x.1 _ _) (B.comp_src_lt n k hkn y.2 x.2 _ _)
  comp_tgt_lt n k hkn y x _ _ :=
    Prod.ext (A.comp_tgt_lt n k hkn y.1 x.1 _ _) (B.comp_tgt_lt n k hkn y.2 x.2 _ _)
  comp_id_left n x _ := Prod.ext (A.comp_id_left n x.1 _) (B.comp_id_left n x.2 _)
  comp_id_right n x _ := Prod.ext (A.comp_id_right n x.1 _) (B.comp_id_right n x.2 _)
  comp_assoc n k hkn z y x _ _ _ _ :=
    Prod.ext (A.comp_assoc n k hkn z.1 y.1 x.1 _ _ _ _) (B.comp_assoc n k hkn z.2 y.2 x.2 _ _ _ _)
  interchange n j k hjk hkn w z y x _ _ _ _ _ _ :=
    Prod.ext (A.interchange n j k hjk hkn w.1 z.1 y.1 x.1 _ _ _ _ _ _)
             (B.interchange n j k hjk hkn w.2 z.2 y.2 x.2 _ _ _ _ _ _)

/-- Pairing of two strict `ω`-functors into a Cartesian product. -/
def prodOmegaPair {X A B : StrictOmegaCat}
    (F : OmegaFunctor X A) (G : OmegaFunctor X B) : OmegaFunctor X (prodOmegaCat A B) where
  mapCell n x := (F.mapCell n x, G.mapCell n x)
  map_src n x := Prod.ext (F.map_src n x) (G.map_src n x)
  map_tgt n x := Prod.ext (F.map_tgt n x) (G.map_tgt n x)
  map_id n x := Prod.ext (F.map_id n x) (G.map_id n x)
  map_comp n k hkn y x h h' := by
    have hS : ∀ (m : Nat) (hkm : k ≤ m) (p : (prodOmegaCat A B).Cell m),
        (prodOmegaCat A B).toGlobularSet.iterSrc m k hkm p =
          (A.toGlobularSet.iterSrc m k hkm p.1, B.toGlobularSet.iterSrc m k hkm p.2) := by
      intro m
      induction m with
      | zero =>
        intro hkm p
        cases k with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
      | succ m ih =>
        intro hkm p
        dsimp only [GlobularSet.iterSrc]
        by_cases hk : k = m + 1
        · subst hk; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]; rfl
        · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]; rfl
    have hT : ∀ (m : Nat) (hkm : k ≤ m) (p : (prodOmegaCat A B).Cell m),
        (prodOmegaCat A B).toGlobularSet.iterTgt m k hkm p =
          (A.toGlobularSet.iterTgt m k hkm p.1, B.toGlobularSet.iterTgt m k hkm p.2) := by
      intro m
      induction m with
      | zero =>
        intro hkm p
        cases k with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hkm)
      | succ m ih =>
        intro hkm p
        dsimp only [GlobularSet.iterTgt]
        by_cases hk : k = m + 1
        · subst hk; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]; rfl
        · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]; rfl
    have h'' : (A.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (F.mapCell n x),
        B.toGlobularSet.iterTgt n k (Nat.le_of_lt hkn) (G.mapCell n x)) =
        (A.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (F.mapCell n y),
        B.toGlobularSet.iterSrc n k (Nat.le_of_lt hkn) (G.mapCell n y)) :=
      (hT n (Nat.le_of_lt hkn) (F.mapCell n x, G.mapCell n x)).symm.trans
        (h'.trans (hS n (Nat.le_of_lt hkn) (F.mapCell n y, G.mapCell n y)))
    exact Prod.ext
      (F.map_comp n k hkn y x h (congrArg Prod.fst h''))
      (G.map_comp n k hkn y x h (congrArg Prod.snd h''))

/-- A bi-closed monoidal structure on `StrictOmegaCat` whose tensor product of `𝕀` with itself
    is the oriented lax Gray square `graySquare` (e.g., Crans's lax Gray tensor product). -/
structure LaxGrayMonoidal where
  tensor : StrictOmegaCat → StrictOmegaCat → StrictOmegaCat
  tensorMap : ∀ {A₁ A₂ B₁ B₂ : StrictOmegaCat},
    OmegaFunctor A₁ B₁ → OmegaFunctor A₂ B₂ → OmegaFunctor (tensor A₁ A₂) (tensor B₁ B₂)
  tensorMap_id : ∀ (A B : StrictOmegaCat),
    tensorMap (omegaId A) (omegaId B) = omegaId (tensor A B)
  tensorMap_comp : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : StrictOmegaCat}
    (g₁ : OmegaFunctor B₁ C₁) (f₁ : OmegaFunctor A₁ B₁)
    (g₂ : OmegaFunctor B₂ C₂) (f₂ : OmegaFunctor A₂ B₂),
    tensorMap (omegaComp g₁ f₁) (omegaComp g₂ f₂) =
      omegaComp (tensorMap g₁ g₂) (tensorMap f₁ f₂)
  assoc : ∀ (A B C : StrictOmegaCat),
    OmegaIso (tensor (tensor A B) C) (tensor A (tensor B C))
  assoc_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : StrictOmegaCat}
    (f : OmegaFunctor A₁ A₂) (g : OmegaFunctor B₁ B₂) (h : OmegaFunctor C₁ C₂),
    omegaComp (assoc A₂ B₂ C₂).toFun (tensorMap (tensorMap f g) h) =
      omegaComp (tensorMap f (tensorMap g h)) (assoc A₁ B₁ C₁).toFun
  leftUnitor : ∀ (A : StrictOmegaCat), OmegaIso (tensor terminalOmegaCat A) A
  leftUnitor_nat : ∀ {A B : StrictOmegaCat} (f : OmegaFunctor A B),
    omegaComp (leftUnitor B).toFun (tensorMap (omegaId terminalOmegaCat) f) =
      omegaComp f (leftUnitor A).toFun
  rightUnitor : ∀ (A : StrictOmegaCat), OmegaIso (tensor A terminalOmegaCat) A
  rightUnitor_nat : ∀ {A B : StrictOmegaCat} (f : OmegaFunctor A B),
    omegaComp (rightUnitor B).toFun (tensorMap f (omegaId terminalOmegaCat)) =
      omegaComp f (rightUnitor A).toFun
  pentagon : ∀ (A B C D : StrictOmegaCat),
    omegaComp (assoc A B (tensor C D)).toFun (assoc (tensor A B) C D).toFun =
      omegaComp (tensorMap (omegaId A) (assoc B C D).toFun)
        (omegaComp (assoc A (tensor B C) D).toFun
          (tensorMap (assoc A B C).toFun (omegaId D)))
  triangle : ∀ (A B : StrictOmegaCat),
    omegaComp (tensorMap (omegaId A) (leftUnitor B).toFun) (assoc A terminalOmegaCat B).toFun =
      tensorMap (rightUnitor A).toFun (omegaId B)
  homL : StrictOmegaCat → StrictOmegaCat → StrictOmegaCat
  adjL : ∀ {Z X Y : StrictOmegaCat},
    OmegaFunctor (tensor Z X) Y → OmegaFunctor Z (homL X Y)
  adjLInv : ∀ {Z X Y : StrictOmegaCat},
    OmegaFunctor Z (homL X Y) → OmegaFunctor (tensor Z X) Y
  adjL_left_inv : ∀ {Z X Y : StrictOmegaCat} (f : OmegaFunctor (tensor Z X) Y),
    adjLInv (adjL f) = f
  adjL_nat_left : ∀ {Z' Z X Y : StrictOmegaCat}
    (f : OmegaFunctor (tensor Z X) Y) (g : OmegaFunctor Z' Z),
    omegaComp (adjL f) g = adjL (omegaComp f (tensorMap g (omegaId X)))
  adjLInv_nat_left : ∀ {Z' Z X Y : StrictOmegaCat}
    (h : OmegaFunctor Z (homL X Y)) (g : OmegaFunctor Z' Z),
    omegaComp (adjLInv h) (tensorMap g (omegaId X)) = adjLInv (omegaComp h g)
  homR : StrictOmegaCat → StrictOmegaCat → StrictOmegaCat
  adjR : ∀ {X Z Y : StrictOmegaCat},
    OmegaFunctor (tensor X Z) Y → OmegaFunctor Z (homR X Y)
  adjRInv : ∀ {X Z Y : StrictOmegaCat},
    OmegaFunctor Z (homR X Y) → OmegaFunctor (tensor X Z) Y
  adjR_left_inv : ∀ {X Z Y : StrictOmegaCat} (f : OmegaFunctor (tensor X Z) Y),
    adjRInv (adjR f) = f
  adjR_nat_left : ∀ {Z' Z X Y : StrictOmegaCat}
    (f : OmegaFunctor (tensor X Z) Y) (g : OmegaFunctor Z' Z),
    omegaComp (adjR f) g = adjR (omegaComp f (tensorMap (omegaId X) g))
  adjRInv_nat_left : ∀ {Z' Z X Y : StrictOmegaCat}
    (h : OmegaFunctor Z (homR X Y)) (g : OmegaFunctor Z' Z),
    omegaComp (adjRInv h) (tensorMap (omegaId X) g) = adjRInv (omegaComp h g)
  squareIso : OmegaIso (tensor walkingArrow walkingArrow) graySquare
  squareIso_vertex : ∀ (i j : Bool),
    squareIso.toFun.mapCell 0
      ((tensorMap (ptArrow i) (ptArrow j)).mapCell 0
        ((leftUnitor terminalOmegaCat).invFun.mapCell 0 PUnit.unit)) =
      sqVertex i j

/-- A diagram of strict `ω`-categories indexed by the underlying 1-category of a strict
    `ω`-category `C` (an object of the underlying category of `Fun(C, ω-Cat)`). -/
structure StrictDiagram (C : StrictOmegaCat) where
  obj : C.Cell 0 → StrictOmegaCat
  map : ∀ (f : C.Cell 1), OmegaFunctor (obj (C.src 0 f)) (obj (C.tgt 0 f))
  map_id : ∀ (x : C.Cell 0),
    map (C.idCell 0 x) =
      (C.src_id 0 x).symm ▸ (C.tgt_id 0 x).symm ▸ omegaId (obj x)
  map_comp : ∀ (g f : C.Cell 1) (h : C.tgt 0 f = C.src 0 g),
    map (C.comp 1 0 (Nat.lt_succ_self 0) g f h) =
      (C.comp_src_eq 0 g f h).symm ▸ (C.comp_tgt_eq 0 g f h).symm ▸
        omegaComp (map g) (h ▸ map f)

/-- A strict natural transformation between two `C`-diagrams in `ω-Cat`. -/
structure StrictNatTrans {C : StrictOmegaCat} (F G : StrictDiagram C) where
  app : ∀ (x : C.Cell 0), OmegaFunctor (F.obj x) (G.obj x)
  naturality : ∀ (f : C.Cell 1),
    omegaComp (G.map f) (app (C.src 0 f)) = omegaComp (app (C.tgt 0 f)) (F.map f)

/-- Identity strict natural transformation. -/
def strictNatId {C : StrictOmegaCat} (F : StrictDiagram C) : StrictNatTrans F F where
  app x := omegaId (F.obj x)
  naturality _ := rfl

/-- Composition of strict natural transformations. -/
def strictNatComp {C : StrictOmegaCat} {F G H : StrictDiagram C}
    (β : StrictNatTrans G H) (α : StrictNatTrans F G) : StrictNatTrans F H where
  app x := omegaComp (β.app x) (α.app x)
  naturality f := by
    change omegaComp (omegaComp (H.map f) (β.app (C.src 0 f))) (α.app (C.src 0 f)) =
      omegaComp (β.app (C.tgt 0 f)) (omegaComp (α.app (C.tgt 0 f)) (F.map f))
    rw [β.naturality f]
    change omegaComp (β.app (C.tgt 0 f)) (omegaComp (G.map f) (α.app (C.src 0 f))) = _
    rw [α.naturality f]

/-- Natural isomorphism of `C`-diagrams in `ω-Cat`. -/
structure StrictNatIso {C : StrictOmegaCat} (F G : StrictDiagram C) where
  toTrans : StrictNatTrans F G
  invTrans : StrictNatTrans G F
  left_inv : strictNatComp invTrans toTrans = strictNatId F
  right_inv : strictNatComp toTrans invTrans = strictNatId G

/-- A monoidal structure on the underlying category `Fun(C, ω-Cat)` of strict diagrams
    and strict natural transformations. -/
structure StrictFunMonoidal (C : StrictOmegaCat) where
  tensor : StrictDiagram C → StrictDiagram C → StrictDiagram C
  unit : StrictDiagram C
  tensorTrans : ∀ {F₁ F₂ G₁ G₂ : StrictDiagram C},
    StrictNatTrans F₁ G₁ → StrictNatTrans F₂ G₂ →
      StrictNatTrans (tensor F₁ F₂) (tensor G₁ G₂)
  tensorTrans_id : ∀ (F G : StrictDiagram C),
    tensorTrans (strictNatId F) (strictNatId G) = strictNatId (tensor F G)
  tensorTrans_comp : ∀ {F₁ F₂ G₁ G₂ H₁ H₂ : StrictDiagram C}
    (β₁ : StrictNatTrans G₁ H₁) (α₁ : StrictNatTrans F₁ G₁)
    (β₂ : StrictNatTrans G₂ H₂) (α₂ : StrictNatTrans F₂ G₂),
    tensorTrans (strictNatComp β₁ α₁) (strictNatComp β₂ α₂) =
      strictNatComp (tensorTrans β₁ β₂) (tensorTrans α₁ α₂)
  assoc : ∀ (F G H : StrictDiagram C),
    StrictNatIso (tensor (tensor F G) H) (tensor F (tensor G H))
  assoc_nat : ∀ {F₁ F₂ G₁ G₂ H₁ H₂ : StrictDiagram C}
    (α : StrictNatTrans F₁ F₂) (β : StrictNatTrans G₁ G₂) (γ : StrictNatTrans H₁ H₂),
    strictNatComp (assoc F₂ G₂ H₂).toTrans (tensorTrans (tensorTrans α β) γ) =
      strictNatComp (tensorTrans α (tensorTrans β γ)) (assoc F₁ G₁ H₁).toTrans
  leftUnitor : ∀ (F : StrictDiagram C), StrictNatIso (tensor unit F) F
  leftUnitor_nat : ∀ {F G : StrictDiagram C} (α : StrictNatTrans F G),
    strictNatComp (leftUnitor G).toTrans (tensorTrans (strictNatId unit) α) =
      strictNatComp α (leftUnitor F).toTrans
  rightUnitor : ∀ (F : StrictDiagram C), StrictNatIso (tensor F unit) F
  rightUnitor_nat : ∀ {F G : StrictDiagram C} (α : StrictNatTrans F G),
    strictNatComp (rightUnitor G).toTrans (tensorTrans α (strictNatId unit)) =
      strictNatComp α (rightUnitor F).toTrans
  pentagon : ∀ (F G H K : StrictDiagram C),
    strictNatComp (assoc F G (tensor H K)).toTrans (assoc (tensor F G) H K).toTrans =
      strictNatComp (tensorTrans (strictNatId F) (assoc G H K).toTrans)
        (strictNatComp (assoc F (tensor G H) K).toTrans
          (tensorTrans (assoc F G H).toTrans (strictNatId K)))
  triangle : ∀ (F G : StrictDiagram C),
    strictNatComp (tensorTrans (strictNatId F) (leftUnitor G).toTrans)
      (assoc F unit G).toTrans =
      tensorTrans (rightUnitor F).toTrans (strictNatId G)

/-- A left-lax transformation between two `𝕀`-diagrams in `ω-Cat`:
    components at `false, true` plus a laxity 1-cell in `homL (F false) (G true)`. -/
structure LaxTransL (M : LaxGrayMonoidal) (F G : StrictDiagram walkingArrow) where
  app : ∀ (b : Bool), OmegaFunctor (F.obj b) (G.obj b)
  lax : OmegaFunctor walkingArrow (M.homL (F.obj false) (G.obj true))
  lax_src : omegaComp lax (ptArrow false) =
    M.adjL (omegaComp (omegaComp (G.map Arrow1.arr) (app false)) (M.leftUnitor (F.obj false)).toFun)
  lax_tgt : omegaComp lax (ptArrow true) =
    M.adjL (omegaComp (omegaComp (app true) (F.map Arrow1.arr)) (M.leftUnitor (F.obj false)).toFun)

/-- A right-lax transformation between two `𝕀`-diagrams in `ω-Cat`:
    components at `false, true` plus a laxity 1-cell in `homR (F false) (G true)`. -/
structure LaxTransR (M : LaxGrayMonoidal) (F G : StrictDiagram walkingArrow) where
  app : ∀ (b : Bool), OmegaFunctor (F.obj b) (G.obj b)
  lax : OmegaFunctor walkingArrow (M.homR (F.obj false) (G.obj true))
  lax_src : omegaComp lax (ptArrow false) =
    M.adjR (omegaComp (omegaComp (G.map Arrow1.arr) (app false)) (M.rightUnitor (F.obj false)).toFun)
  lax_tgt : omegaComp lax (ptArrow true) =
    M.adjR (omegaComp (omegaComp (app true) (F.map Arrow1.arr)) (M.rightUnitor (F.obj false)).toFun)

/-- Pointwise tensor product of two `C`-diagrams in `ω-Cat`. -/
def pointwiseTensorDiagram (M : LaxGrayMonoidal) (C : StrictOmegaCat)
    (F G : StrictDiagram C) : StrictDiagram C where
  obj x := M.tensor (F.obj x) (G.obj x)
  map f := M.tensorMap (F.map f) (G.map f)
  map_id x := by
    have hgen : ∀ (a b : C.Cell 0) (ha : a = x) (hb : b = x)
        (f1 : OmegaFunctor (F.obj a) (F.obj b)) (g1 : OmegaFunctor (G.obj a) (G.obj b)),
        f1 = ha.symm ▸ hb.symm ▸ omegaId (F.obj x) →
        g1 = ha.symm ▸ hb.symm ▸ omegaId (G.obj x) →
        M.tensorMap f1 g1 = ha.symm ▸ hb.symm ▸ omegaId (M.tensor (F.obj x) (G.obj x)) := by
      intro a b ha hb f1 g1 hf hg
      subst ha; subst hb; subst hf; subst hg
      exact M.tensorMap_id _ _
    exact hgen _ _ (C.src_id 0 x) (C.tgt_id 0 x) (F.map (C.idCell 0 x)) (G.map (C.idCell 0 x))
      (F.map_id x) (G.map_id x)
  map_comp g f h := by
    have hgen : ∀ (a b c d e : C.Cell 0) (ha : a = c) (hb : b = e) (hd : d = C.src 0 g)
        (ff : OmegaFunctor (F.obj c) (F.obj d)) (fg : OmegaFunctor (F.obj (C.src 0 g)) (F.obj e))
        (gf : OmegaFunctor (G.obj c) (G.obj d)) (gg : OmegaFunctor (G.obj (C.src 0 g)) (G.obj e))
        (fc : OmegaFunctor (F.obj a) (F.obj b)) (gc : OmegaFunctor (G.obj a) (G.obj b)),
        fc = ha.symm ▸ hb.symm ▸ omegaComp fg (hd ▸ ff) →
        gc = ha.symm ▸ hb.symm ▸ omegaComp gg (hd ▸ gf) →
        M.tensorMap fc gc =
          ha.symm ▸ hb.symm ▸ omegaComp (M.tensorMap fg gg) (hd ▸ M.tensorMap ff gf) := by
      intro a b c d e ha hb hd ff fg gf gg fc gc hfc hgc
      subst ha; subst hb; subst hd; subst hfc; subst hgc
      exact M.tensorMap_comp fg ff gg gf
    exact hgen _ _ _ _ _ (C.comp_src_eq 0 g f h) (C.comp_tgt_eq 0 g f h) h
      (F.map f) (F.map g) (G.map f) (G.map g)
      (F.map (C.comp 1 0 (Nat.lt_succ_self 0) g f h))
      (G.map (C.comp 1 0 (Nat.lt_succ_self 0) g f h))
      (F.map_comp g f h) (G.map_comp g f h)

/-- **Main Theorem (MathOverflow 464415)**:
    For every lax Gray bi-closed monoidal structure `M` on strict `ω`-categories:
    1. There is no strict `ω`-functor `graySquare → graySquare` swapping `(false, true) ↔ (true, false)`
       while fixing `(false, false)` and `(true, true)`.
    2. The lax Gray tensor product is NOT a `Gray`-enriched functor:
       - it cannot be enriched on `homL` (no strict `ω`-functor `homL 1 𝕀 → homL (𝕀 ⊗ 1) (𝕀 ⊗ 𝕀)`
         extending `𝕀 ⊗ (-)` on 0-cells),
       - it cannot be enriched on `homR` (no strict `ω`-functor `homR 1 𝕀 → homR (1 ⊗ 𝕀) (𝕀 ⊗ 𝕀)`
         extending `(-) ⊗ 𝕀` on 0-cells),
       - it cannot be enriched as a Cartesian functor `homL 1 𝕀 × homL 1 𝕀 → homL (1 ⊗ 1) (𝕀 ⊗ 𝕀)`
         extending `(f, g) ↦ f ⊗ g` on 0-cells.
    3. For every strict `ω`-category `C`, the underlying category `Fun(C, ω-Cat)` of strict
       `ω`-functors and strict natural transformations DOES admit a degree-wise Gray tensor
       product making it a monoidal category.
    4. For `C = 𝕀`, neither the left-lax nor the right-lax functor category `Fun_lax(𝕀, ω-Cat)`
       admits a degree-wise Gray tensor product on morphisms extending `(α, β) ↦ α_b ⊗ β_b` at
       each object `b ∈ 𝕀`. -/
theorem main :
    (¬ ∃ τ : OmegaFunctor graySquare graySquare,
      ∀ i j : Bool, τ.mapCell 0 (sqVertex i j) = sqVertex j i) ∧
    (∀ M : LaxGrayMonoidal,
      (¬ ∃ Φ : OmegaFunctor (M.homL terminalOmegaCat walkingArrow)
            (M.homL (M.tensor walkingArrow terminalOmegaCat) (M.tensor walkingArrow walkingArrow)),
        ∀ i : Bool,
          omegaComp Φ (M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun)) =
            M.adjL (omegaComp (M.tensorMap (omegaId walkingArrow) (ptArrow i))
              (M.leftUnitor (M.tensor walkingArrow terminalOmegaCat)).toFun)) ∧
      (¬ ∃ Ψ : OmegaFunctor (M.homR terminalOmegaCat walkingArrow)
            (M.homR (M.tensor terminalOmegaCat walkingArrow) (M.tensor walkingArrow walkingArrow)),
        ∀ i : Bool,
          omegaComp Ψ (M.adjR (omegaComp (ptArrow i) (M.leftUnitor terminalOmegaCat).toFun)) =
            M.adjR (omegaComp (M.tensorMap (ptArrow i) (omegaId walkingArrow))
              (M.rightUnitor (M.tensor terminalOmegaCat walkingArrow)).toFun)) ∧
      (¬ ∃ Θ : OmegaFunctor
            (prodOmegaCat (M.homL terminalOmegaCat walkingArrow)
              (M.homL terminalOmegaCat walkingArrow))
            (M.homL (M.tensor terminalOmegaCat terminalOmegaCat) (M.tensor walkingArrow walkingArrow)),
        ∀ i j : Bool,
          omegaComp Θ
            (prodOmegaPair
              (M.adjL (omegaComp (ptArrow i) (M.rightUnitor terminalOmegaCat).toFun))
              (M.adjL (omegaComp (ptArrow j) (M.rightUnitor terminalOmegaCat).toFun))) =
            M.adjL (omegaComp (M.tensorMap (ptArrow i) (ptArrow j))
              (M.leftUnitor (M.tensor terminalOmegaCat terminalOmegaCat)).toFun)) ∧
      (∀ C : StrictOmegaCat,
        ∃ S : StrictFunMonoidal C, S.tensor = pointwiseTensorDiagram M C) ∧
      (¬ ∃ tenL : ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow},
            LaxTransL M F₁ G₁ → LaxTransL M F₂ G₂ →
              LaxTransL M (pointwiseTensorDiagram M walkingArrow F₁ F₂)
                (pointwiseTensorDiagram M walkingArrow G₁ G₂),
        ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow}
          (α : LaxTransL M F₁ G₁) (β : LaxTransL M F₂ G₂) (b : Bool),
          (tenL α β).app b = M.tensorMap (α.app b) (β.app b)) ∧
      (¬ ∃ tenR : ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow},
            LaxTransR M F₁ G₁ → LaxTransR M F₂ G₂ →
              LaxTransR M (pointwiseTensorDiagram M walkingArrow F₁ F₂)
                (pointwiseTensorDiagram M walkingArrow G₁ G₂),
        ∀ {F₁ F₂ G₁ G₂ : StrictDiagram walkingArrow}
          (α : LaxTransR M F₁ G₁) (β : LaxTransR M F₂ G₂) (b : Bool),
          (tenR α β).app b = M.tensorMap (α.app b) (β.app b))) := by
  sorry

end OMA.S_mo_464415
