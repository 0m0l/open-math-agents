import Mathlib.Data.Int.Basic

/-!
# Cohomology of Higher-Codimensional Subspace Arrangements (MO 373040)

This statement formalizes concrete, computable results for the cohomology and
cohomology ring of the complement of a higher-codimensional (possibly mixed-dimension)
subspace arrangement `A = {V_1, ..., V_k}` in `C^n`:

1. **Phillip Hall's Theorem & Goresky-MacPherson Euler Characteristic**:
   For any finite poset on `Fin m`, any Mobius function `mu` agrees on strict
   intervals `a < b` with the reduced Euler characteristic of the order complex
   `Delta(a, b)` (the alternating sum over chains in `(a, b)`). Consequently,
   for any finite intersection lattice of a nonempty central complex subspace
   arrangement (where all real codimensions `2 * cdim x` are even and `bot < top`),
   the Goresky-MacPherson Euler characteristic `sum_x (-1)^(2 * cdim x) * mu(bot, x)`
   vanishes.

2. **Yuzvinsky-Feichtner Atomic CDGA `(D(A), d, *)`**:
   For any finite subspace lattice `L` (with strictly monotone, submodular complex
   codimension `cdim`) and proper subspaces `A : Fin k -> L.Elem`, the atomic
   cochain complex `D(A)` with basis `e_s` (`s : Fin k -> Bool`), cohomological
   degree `2 * cdim(join s) - |s|`, differential
   `d(e_s) = sum_{i in s, join(s \ {i}) = join(s)} (-1)^(pos(s, i)) e_{s \ {i}}`,
   and transverse product
   `e_s * e_t = (-1)^(inv(s, t)) e_{s u t}` when `cdim(join s) + cdim(join t) = cdim(join(s u t))`
   (and `0` otherwise) is a strictly associative, unital, graded-commutative
   differential graded algebra over `Int`, graded by the intersection lattice `L`,
   which recovers the classical Orlik-Solomon relations on circuits and vanishes on
   independent sets of hyperplanes.

3. **Concrete Mixed-Codimension Example in `C^3`**:
   For the three subspaces `V_1 = {z_1 = 0}` (complex codim 1),
   `V_2 = {z_2 = z_3 = 0}` (complex codim 2), and
   `V_3 = {z_1 + z_2 = 0, z_3 = 0}` (complex codim 2) in `C^3`, we compute the
   exact atomic CDGA relations: `e_{1}, e_{2}, e_{3}, e_{1,2}, e_{1,3}, e_{2,3}`
   are cocycles, `e_{1} * e_{2} = e_{1,2}`, `e_{1} * e_{3} = e_{1,3}`,
   `e_{2} * e_{3} = 0`, while `d(e_{1,2,3}) = e_{2,3} - e_{1,3} + e_{1,2}` gives
   the nontrivial cohomology ring relation `[e_{2,3}] = [e_{1}] * ([e_{3}] - [e_{2}])`
   in `H^4`, matching the Mobius values `mu(0, 1) = 2` and `chi_GM = 0`.
-/

namespace OMA.S_mo_373040

/-- Koszul sign `(-1)^n` for an integer `n`. -/
def koszulSign (n : Int) : Int :=
  if n % 2 == 0 then 1 else -1

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Extend a subset `s : Fin k → Bool` by a boolean `b` at the last index `Fin.last k`. -/
def maskSnoc {k : Nat} (s : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then s ⟨i.val, h⟩ else b

/-- Sum of `f` over all subsets `s : Fin k → Bool`. -/
def maskSum : (k : Nat) → ((Fin k → Bool) → Int) → Int
  | 0, f => f Fin.elim0
  | k + 1, f =>
      maskSum k (fun s => f (maskSnoc s false)) +
      maskSum k (fun s => f (maskSnoc s true))

/-- Cardinality of a subset `s : Fin k → Bool`. -/
def maskCard {k : Nat} (s : Fin k → Bool) : Nat :=
  (finSum k (fun i => if s i then 1 else 0)).toNat

/-- Number of elements `j < i` belonging to `s` (0-based position of `i` in `s`). -/
def maskPos {k : Nat} (s : Fin k → Bool) (i : Fin k) : Nat :=
  (finSum k (fun j => if s j && decide (j.val < i.val) then 1 else 0)).toNat

/-- Number of inversions `(i, j)` with `i ∈ s`, `j ∈ t`, and `j < i`. -/
def maskInv {k : Nat} (s t : Fin k → Bool) : Nat :=
  (finSum k (fun i => finSum k (fun j =>
    if s i && t j && decide (j.val < i.val) then 1 else 0))).toNat

/-- Decidable equality on subsets `Fin k → Bool`. -/
def maskEq : {k : Nat} → (Fin k → Bool) → (Fin k → Bool) → Bool
  | 0, _, _ => true
  | k + 1, s, t =>
      (s (Fin.last k) == t (Fin.last k)) &&
      maskEq (fun i => s i.castSucc) (fun i => t i.castSucc)

/-- Union of two subsets `Fin k → Bool`. -/
def maskUnion {k : Nat} (s t : Fin k → Bool) : Fin k → Bool :=
  fun i => s i || t i

/-- Removal of a single element `i` from a subset `s`. -/
def maskErase {k : Nat} (s : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  fun j => if j == i then false else s j

/-- Strict order relation derived from a Boolean partial order `le`. -/
def strictLt {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) : Bool :=
  le a b && !(a == b)

/-- A finite poset on `Fin m` given by a Boolean relation `le`. -/
structure FinPoset (m : Nat) where
  le : Fin m → Fin m → Bool
  le_refl : ∀ x, le x x = true
  le_trans : ∀ x y z, le x y = true → le y z = true → le x z = true
  le_antisymm : ∀ x y, le x y = true → le y x = true → x = y

/-- Predicate checking that `s` is a chain strictly inside the open interval `(a, b)`. -/
def isOpenChain {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) (s : Fin m → Bool) : Bool :=
  let rec allIn : (n : Nat) → (Fin n → Bool) → Bool
    | 0, _ => true
    | n + 1, p => p (Fin.last n) && allIn n (fun i => p i.castSucc)
  allIn m (fun x => !s x || (strictLt le a x && strictLt le x b)) &&
  allIn m (fun x => allIn m (fun y => !(s x && s y) || (le x y || le y x)))

/-- Reduced Euler characteristic of the order complex `Delta(a, b)` via chains in `(a, b)`. -/
def orderComplexChi {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) : Int :=
  maskSum m (fun s => if isOpenChain le a b s then koszulSign ((maskCard s : Int) + 1) else 0)

/-- Defining equations of the Mobius function `mu` on a finite poset `P`. -/
def IsMobius {m : Nat} (P : FinPoset m) (mu : Fin m → Fin m → Int) : Prop :=
  (∀ a, mu a a = 1) ∧
  (∀ a b, strictLt P.le a b = true →
    finSum m (fun x => if P.le a x && P.le x b then mu a x else 0) = 0) ∧
  (∀ a b, P.le a b = false → mu a b = 0)

/-- Goresky-MacPherson Euler characteristic `sum_x (-1)^(realCodim x) * mu(bot, x)`. -/
def gmEulerChar {m : Nat} (realCodim : Fin m → Nat) (mu : Fin m → Fin m → Int) (bot : Fin m) : Int :=
  finSum m (fun x => koszulSign (realCodim x : Int) * mu bot x)

/--
An intersection lattice of linear subspaces in `C^n` equipped with complex codimension `cdim`
(so real codimension is `2 * cdim x`). Submodularity reflects
`dim(U + V) + dim(U ∩ V) = dim U + dim V`.
-/
structure SubspaceLattice where
  Elem : Type
  beq : Elem → Elem → Bool
  beq_iff : ∀ x y, beq x y = true ↔ x = y
  le : Elem → Elem → Prop
  join : Elem → Elem → Elem
  meet : Elem → Elem → Elem
  bot : Elem
  cdim : Elem → Nat
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ x y z, le x z → le y z → le (join x y) z
  meet_le_left : ∀ x y, le (meet x y) x
  meet_le_right : ∀ x y, le (meet x y) y
  le_meet : ∀ x y z, le z x → le z y → le z (meet x y)
  cdim_bot : cdim bot = 0
  cdim_mono : ∀ x y, le x y → cdim x ≤ cdim y
  cdim_strict_mono : ∀ x y, le x y → x ≠ y → cdim x < cdim y
  cdim_submod : ∀ x y, cdim (join x y) + cdim (meet x y) ≤ cdim x + cdim y

/-- Join of the subspaces indexed by a subset `s : Fin k → Bool`. -/
def joinOf (L : SubspaceLattice) : {k : Nat} → (Fin k → L.Elem) → (Fin k → Bool) → L.Elem
  | 0, _, _ => L.bot
  | k + 1, A, s =>
      let rest := joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)
      if s (Fin.last k) then L.join rest (A (Fin.last k)) else rest

/-- Cochains in the Yuzvinsky-Feichtner atomic complex `D(A)`. -/
abbrev Cochain (k : Nat) := (Fin k → Bool) → Int

/-- Zero cochain in `D(A)`. -/
def cochainZero (k : Nat) : Cochain k := fun _ => 0

/-- Addition of cochains in `D(A)`. -/
def cochainAdd {k : Nat} (f g : Cochain k) : Cochain k := fun s => f s + g s

/-- Scalar multiplication of a cochain by an integer. -/
def cochainSmul {k : Nat} (c : Int) (f : Cochain k) : Cochain k := fun s => c * f s

/-- Basis element `e_s` of `D(A)`. -/
def basis {k : Nat} (s : Fin k → Bool) : Cochain k :=
  fun t => if maskEq s t then 1 else 0

/-- Unit element `e_emptyset` of `D(A)`. -/
def unitCochain (k : Nat) : Cochain k := basis (fun _ => false)

/-- Cohomological degree `2 * cdim(join s) - |s|` of basis element `e_s`. -/
def atomicDeg (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) : Int :=
  2 * (L.cdim (joinOf L A s) : Int) - (maskCard s : Int)

/-- Matrix coefficient of `e_t` in `d(e_s)`. -/
def diffBasisCoeff (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (s t : Fin k → Bool) : Int :=
  finSum k (fun i =>
    if s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) && maskEq (maskErase s i) t
    then koszulSign (maskPos s i : Int)
    else 0)

/-- The Yuzvinsky-Feichtner differential `d : D(A) → D(A)`. -/
def atomicDiff (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k) : Cochain k :=
  fun t => maskSum k (fun s => f s * diffBasisCoeff L A s t)

/-- Matrix coefficient of `e_u` in `e_s * e_t`. -/
def mulBasisCoeff (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (s t u : Fin k → Bool) : Int :=
  if (L.cdim (joinOf L A s) + L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t))) &&
     maskEq (maskUnion s t) u
  then koszulSign (maskInv s t : Int)
  else 0

/-- The Yuzvinsky-Feichtner product `D(A) × D(A) → D(A)`. -/
def atomicMul (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (f g : Cochain k) : Cochain k :=
  fun u => maskSum k (fun s => maskSum k (fun t => f s * g t * mulBasisCoeff L A s t u))

/-- Classical Orlik-Solomon boundary `sum_{i in s} (-1)^(pos(s, i)) e_{s \ {i}}`. -/
def osBoundary {k : Nat} (s : Fin k → Bool) : Cochain k :=
  fun t => finSum k (fun i =>
    if s i && maskEq (maskErase s i) t then koszulSign (maskPos s i : Int) else 0)

/--
Five-element intersection lattice of the concrete mixed-codimension arrangement in `C^3`:
- `0`: `bot = C^3` (complex codim 0)
- `1`: `V_1 = {z_1 = 0}` (complex codim 1)
- `2`: `V_2 = {z_2 = z_3 = 0}` (complex codim 2)
- `3`: `V_3 = {z_1 + z_2 = 0, z_3 = 0}` (complex codim 2)
- `4`: `top = {0}` (complex codim 3)
-/
def mixLe (x y : Fin 5) : Bool :=
  (x == 0) || (y == 4) || (x == y)

/-- Join operation on the 5-element mixed-codimension intersection lattice. -/
def mixJoin (x y : Fin 5) : Fin 5 :=
  if x == 0 then y
  else if y == 0 then x
  else if x == y then x
  else 4

/-- Meet operation on the 5-element mixed-codimension intersection lattice. -/
def mixMeet (x y : Fin 5) : Fin 5 :=
  if x == 4 then y
  else if y == 4 then x
  else if x == y then x
  else 0

/-- Complex codimension function on the 5-element mixed-codimension lattice. -/
def mixCdim (x : Fin 5) : Nat :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 3

/-- The 3-subspace mixed-codimension arrangement `(V_1, V_2, V_3)` in `C^3`. -/
def mixArr : Fin 3 → Fin 5
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

/-- Helper to build a subset of `Fin 3` from three booleans. -/
def mask3 (b0 b1 b2 : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

theorem main :
    -- Part I: Phillip Hall's theorem & Goresky-MacPherson Euler characteristic vanishing
    (∀ (m : Nat) (P : FinPoset m) (mu : Fin m → Fin m → Int),
      IsMobius P mu →
      (∀ a b, strictLt P.le a b = true → mu a b = orderComplexChi P.le a b) ∧
      (∀ (cdim : Fin m → Nat) (bot top : Fin m),
        (∀ x, P.le bot x = true) →
        (∀ x, P.le x top = true) →
        strictLt P.le bot top = true →
        gmEulerChar (fun x => 2 * cdim x) mu bot = 0)) ∧
    -- Part II: Yuzvinsky-Feichtner atomic CDGA for arbitrary complex subspace arrangements
    (∀ (L : SubspaceLattice) (k : Nat) (A : Fin k → L.Elem),
      (∀ i, 0 < L.cdim (A i)) →
      -- (1) d^2 = 0
      (∀ f : Cochain k, atomicDiff L A (atomicDiff L A f) = cochainZero k) ∧
      -- (2) d preserves the intersection-lattice grading and raises degree by 1
      (∀ s t : Fin k → Bool,
        diffBasisCoeff L A s t ≠ 0 →
        joinOf L A t = joinOf L A s ∧ atomicDeg L A t = atomicDeg L A s + 1) ∧
      -- (3) Unitality
      (∀ f : Cochain k,
        atomicMul L A (unitCochain k) f = f ∧ atomicMul L A f (unitCochain k) = f) ∧
      -- (4) Strict associativity
      (∀ f g h : Cochain k,
        atomicMul L A (atomicMul L A f g) h = atomicMul L A f (atomicMul L A g h)) ∧
      -- (5) Graded commutativity on homogeneous basis elements
      (∀ s t : Fin k → Bool,
        atomicMul L A (basis s) (basis t) =
          cochainSmul (koszulSign (atomicDeg L A s * atomicDeg L A t))
            (atomicMul L A (basis t) (basis s))) ∧
      -- (6) Graded Leibniz rule on homogeneous basis elements
      (∀ s t : Fin k → Bool,
        atomicDiff L A (atomicMul L A (basis s) (basis t)) =
          cochainAdd
            (atomicMul L A (atomicDiff L A (basis s)) (basis t))
            (cochainSmul (koszulSign (atomicDeg L A s))
              (atomicMul L A (basis s) (atomicDiff L A (basis t))))) ∧
      -- (7) Classical Orlik-Solomon specialization: vanishes on independent hyperplane sets,
      --     and equals the Orlik-Solomon boundary on circuits
      (∀ s : Fin k → Bool,
        (∀ i, L.cdim (A i) = 1) →
        L.cdim (joinOf L A s) = maskCard s →
        atomicDiff L A (basis s) = cochainZero k) ∧
      (∀ s : Fin k → Bool,
        (∀ i, s i = true → joinOf L A (maskErase s i) = joinOf L A s) →
        atomicDiff L A (basis s) = osBoundary s)) ∧
    -- Part III: Concrete mixed-codimension arrangement in C^3
    (∃ (L : SubspaceLattice) (P : FinPoset 5) (mu : Fin 5 → Fin 5 → Int),
      (∃ (h : L.Elem = Fin 5),
        let cast : Fin 5 → L.Elem := fun x => h.symm.rec x
        let A : Fin 3 → L.Elem := fun i => cast (mixArr i)
        (∀ x, L.cdim (cast x) = mixCdim x) ∧
        (∀ x y, L.join (cast x) (cast y) = cast (mixJoin x y)) ∧
        (∀ x y, L.meet (cast x) (cast y) = cast (mixMeet x y)) ∧
        -- Cocycle degrees: deg(e_1) = 1, deg(e_2) = deg(e_3) = 3, deg(e_12) = deg(e_13) = deg(e_23) = 4
        atomicDeg L A (mask3 true false false) = 1 ∧
        atomicDeg L A (mask3 false true false) = 3 ∧
        atomicDeg L A (mask3 false false true) = 3 ∧
        atomicDeg L A (mask3 true true false) = 4 ∧
        atomicDeg L A (mask3 true false true) = 4 ∧
        atomicDeg L A (mask3 false true true) = 4 ∧
        atomicDeg L A (mask3 true true true) = 3 ∧
        -- All 1- and 2-subset generators are cocycles
        atomicDiff L A (basis (mask3 true false false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true true)) = cochainZero 3 ∧
        -- Transverse vs non-transverse products
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false true false)) =
          basis (mask3 true true false) ∧
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false false true)) =
          basis (mask3 true false true) ∧
        atomicMul L A (basis (mask3 false true false)) (basis (mask3 false false true)) =
          cochainZero 3 ∧
        -- Nontrivial higher-codimensional boundary relation in H^4:
        -- d(e_{1,2,3}) = e_{2,3} - e_{1,3} + e_{1,2}
        atomicDiff L A (basis (mask3 true true true)) =
          cochainAdd (basis (mask3 false true true))
            (cochainAdd (cochainSmul (-1) (basis (mask3 true false true)))
              (basis (mask3 true true false)))) ∧
      P.le = mixLe ∧
      IsMobius P mu ∧
      mu 0 0 = 1 ∧ mu 0 1 = -1 ∧ mu 0 2 = -1 ∧ mu 0 3 = -1 ∧ mu 0 4 = 2 ∧
      gmEulerChar (fun x => 2 * mixCdim x) mu 0 = 0) := by
  sorry

end OMA.S_mo_373040
