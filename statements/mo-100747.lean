import Mathlib.Logic.Basic

namespace OMA.S_mo_100747

-- ============================================================================
-- 1. Untwisted Affine Dynkin Diagrams, Orientations, and Euler/Cartan Forms
-- ============================================================================

/-- Finite integer sum over `Fin n` (first-principles, zero extra imports). -/
def intSumAux : ∀ (k n : Nat), k ≤ n → (Fin n → Int) → Int
  | 0, _, _, _ => 0
  | k + 1, n, h, f => intSumAux k n (Nat.le_of_succ_le h) f + f ⟨k, h⟩

/-- Sum of `f : Fin n → Int` over all indices. -/
def intSum {n : Nat} (f : Fin n → Int) : Int :=
  intSumAux n n (Nat.le_refl n) f

/-- Simply-laced untwisted affine Dynkin diagram on `n` vertices (`Fin n`),
    equipped with symmetric irreflexive adjacency and the minimal positive
    null root `delta` satisfying the affine Cartan balance `2 * delta v = sum_{w ~ v} delta w`. -/
structure AffineDiagram (n : Nat) where
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ u v, adj u v = adj v u
  adj_irrefl : ∀ v, adj v v = false
  delta : Fin n → Nat
  delta_pos : ∀ v, 1 ≤ delta v
  delta_balanced : ∀ v,
    2 * (delta v : Int) = intSum (fun w => if adj v w then (delta w : Int) else 0)

/-- An orientation of a simply-laced affine Dynkin diagram: every undirected edge
    `{u, v}` is directed in exactly one direction (`arrow u v = true` or `arrow v u = true`). -/
structure Orientation {n : Nat} (D : AffineDiagram n) where
  arrow : Fin n → Fin n → Bool
  arrow_edge : ∀ u v, arrow u v = true → D.adj u v = true
  arrow_orient : ∀ u v, D.adj u v = true →
    (arrow u v = true ∧ arrow v u = false) ∨ (arrow u v = false ∧ arrow v u = true)

/-- Standard basis dimension vector `e_v : Fin n → Int`. -/
def basisVec {n : Nat} (v : Fin n) : Fin n → Int :=
  fun i => if i = v then 1 else 0

/-- Null root as an integer dimension vector `delta : Fin n → Int`. -/
def deltaVec {n : Nat} (D : AffineDiagram n) : Fin n → Int :=
  fun i => (D.delta i : Int)

/-- Vertex-embedding dimension map `iota_v : Z^2 -> Z^n` associated to a vertex `v`,
    sending `(a, b)` to `a * (delta - e_v) + b * e_v` (the sub-root lattice of `U_q(sl_2_hat)`). -/
def vertexEmbed {n : Nat} (D : AffineDiagram n) (v : Fin n) (a b : Int) : Fin n → Int :=
  fun i => a * (deltaVec D i - basisVec v i) + b * basisVec v i

/-- Euler-Ringel bilinear form `<alpha, beta>_Q = sum_i alpha_i beta_i - sum_{i -> j} alpha_i beta_j`
    of an oriented affine quiver `(D, ori)`. -/
def eulerForm {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α β : Fin n → Int) : Int :=
  intSum (fun i => α i * β i) -
    intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β j else 0))

/-- Symmetrized Cartan/Tits bilinear form `(alpha, beta)_D = 2 sum_i alpha_i beta_i - sum_{i ~ j} alpha_i beta_j`
    of the underlying undirected affine Dynkin diagram `D`. -/
def cartanForm {n : Nat} (D : AffineDiagram n) (α β : Fin n → Int) : Int :=
  2 * intSum (fun i => α i * β i) -
    intSum (fun i => intSum (fun j => if D.adj i j then α i * β j else 0))

/-- Euler-Ringel bilinear form of the Kronecker quiver `K_2` (2 parallel arrows `0 => 1`). -/
def kroneckerEuler (a1 b1 a2 b2 : Int) : Int :=
  a1 * a2 + b1 * b2 - 2 * a1 * b2

/-- Symmetrized Cartan bilinear form of the Kronecker quiver `K_2` (`affine A_1`). -/
def kroneckerCartan (a1 b1 a2 b2 : Int) : Int :=
  2 * a1 * a2 + 2 * b1 * b2 - 2 * a1 * b2 - 2 * b1 * a2

/-- Sum of null-root labels over outgoing neighbors of `v` in orientation `ori`. -/
def outDeltaSum {n : Nat} {D : AffineDiagram n} (ori : Orientation D) (v : Fin n) : Int :=
  intSum (fun w => if ori.arrow v w then (D.delta w : Int) else 0)

/-- Whether orientation `ori` equips `(e_v, delta - e_v)` with the exact Kronecker Euler
    pairing `(-2, 0)` or `(0, -2)` required for a full exact abelian embedding
    `Rep(K_2) -> Rep(Q)` with simples of dimensions `e_v` and `delta - e_v`. -/
def HasKroneckerEulerPairing {n : Nat} {D : AffineDiagram n}
    (ori : Orientation D) (v : Fin n) : Prop :=
  let ev := basisVec v
  let dv := fun i => deltaVec D i - basisVec v i
  (eulerForm ori ev dv = -2 ∧ eulerForm ori dv ev = 0) ∨
  (eulerForm ori ev dv = 0 ∧ eulerForm ori dv ev = -2)

-- ============================================================================
-- 2. Explicit Exceptional Untwisted Affine Dynkin Diagrams: E_6^, E_7^, E_8^
-- ============================================================================

/-- Adjacency matrix for untwisted affine `E_6^` on 7 vertices:
    central node `0` (`delta = 3`) with three legs `0-1-2`, `0-3-4`, `0-5-6`. -/
def adjE6Hat (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => true
  | 0, 3 | 3, 0 | 3, 4 | 4, 3 => true
  | 0, 5 | 5, 0 | 5, 6 | 6, 5 => true
  | _, _ => false

/-- Minimal positive null root of `E_6^`: `(3, 2, 1, 2, 1, 2, 1)`. -/
def deltaE6Hat (v : Fin 7) : Nat :=
  match v.val with
  | 0 => 3
  | 1 | 3 | 5 => 2
  | _ => 1

/-- Adjacency matrix for untwisted affine `E_7^` on 8 vertices:
    long path `0-1-2-3-4-5-6` with central node `3` (`delta = 4`),
    and the valence-1 vertex `7` (`delta = 2`) adjacent to `3`. -/
def adjE7Hat (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 => true
  | 3, 7 | 7, 3 => true
  | _, _ => false

/-- Minimal positive null root of `E_7^`: `(1, 2, 3, 4, 3, 2, 1, 2)`. -/
def deltaE7Hat (v : Fin 8) : Nat :=
  match v.val with
  | 0 | 6 => 1
  | 1 | 5 | 7 => 2
  | 2 | 4 => 3
  | _ => 4

/-- Adjacency matrix for untwisted affine `E_8^` on 9 vertices:
    path `0-1-2-3-4-5-6-7` with central node `5` (`delta = 6`),
    and valence-1 vertex `8` (`delta = 3`) adjacent to `5`. -/
def adjE8Hat (u v : Fin 9) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 => true
  | 6, 7 | 7, 6 | 5, 8 | 8, 5 => true
  | _, _ => false

/-- Minimal positive null root of `E_8^`: `(1, 2, 3, 4, 5, 6, 4, 2, 3)`. -/
def deltaE8Hat (v : Fin 9) : Nat :=
  match v.val with
  | 0 => 1
  | 1 | 7 => 2
  | 2 | 8 => 3
  | 3 | 6 => 4
  | 4 => 5
  | _ => 6

-- ============================================================================
-- 3. BGP / Weyl Reflections (Derived-Category Resolution)
-- ============================================================================

/-- Simple Weyl / BGP reflection `s_u(alpha) = alpha - (alpha, e_u)_D * e_u` on `Z^n`. -/
def weylReflect {n : Nat} (D : AffineDiagram n) (u : Fin n) (α : Fin n → Int) : Fin n → Int :=
  fun i => α i - cartanForm D α (basisVec u) * basisVec u i

/-- Composition of a list of simple BGP / Weyl reflections (applied right-to-left). -/
def weylWord {n : Nat} (D : AffineDiagram n) : List (Fin n) → (Fin n → Int) → (Fin n → Int)
  | [], α => α
  | u :: us, α => weylReflect D u (weylWord D us α)

/-- A valid path `v_0, v_1, ..., v_m` in `D` is a non-empty list where consecutive vertices are adjacent. -/
def IsAdjPath {n : Nat} (D : AffineDiagram n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => D.adj u v = true ∧ IsAdjPath D (v :: rest)

/-- Explicit BGP reflection word along a path `u_0 - u_1 - ... - u_m`:
    for each edge `u - v`, `s_u s_v` maps `e_u |-> e_v` and fixes `delta`. -/
def pathWeylWord {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | [_] => []
  | u :: v :: rest => pathWeylWord (v :: rest) ++ [u, v]

-- ============================================================================
-- 4. Main Theorem (Answering MO 100747)
-- ============================================================================

/-- Complete first-principles resolution of MO 100747 (*Vertex embeddings of quantum groups
    via quivers*):

    1. **General Euler-Form Criterion & Exact Abelian Obstruction**:
       For any simply-laced untwisted affine Dynkin diagram `D`, any orientation `ori`,
       and any vertex `v`:
       - (1A) `eulerForm ori alpha beta + eulerForm ori beta alpha = cartanForm D alpha beta`
         (the symmetrized Cartan form is orientation-independent).
       - (1B) The vertex-embedding map `iota_v(a, b) = a * (delta - e_v) + b * e_v` is injective,
         maps `(1, 1) |-> delta`, and is an exact isometry from `kroneckerCartan` to `cartanForm D`.
       - (1C) Exact discrepancy formula for the asymmetric Ringel-Hall Euler form:
         `eulerForm ori (iota_v(a1, b1)) (iota_v(a2, b2)) - kroneckerEuler a1 b1 a2 b2`
         equals the pure skew-symmetric 2-cocycle `(eulerForm ori e_v delta - 1) * (b1 * a2 - a1 * b2)`.
       - (1D) `HasKroneckerEulerPairing ori v` holds iff `outDeltaSum ori v = delta v - 1` or `delta v + 1`.
       - (1E) Hom-orthogonality obstruction: at any valence-1 vertex `v` with `delta v >= 2`,
         every orientation forces `eulerForm ori e_v (delta - e_v) >= 1` or
         `eulerForm ori (delta - e_v) e_v >= 1`, so no Hom-orthogonal pair `(X, Y)` of
         dimensions `(e_v, delta - e_v)` can exist in `Rep(Q)` for any orientation.

    2. **Complete Classification on Exceptional Affine Diagrams `E_6^`, `E_7^`, `E_8^`**:
       There exist valid `AffineDiagram` structures realizing `E_6^`, `E_7^`, `E_8^` such that:
       - In `E_6^`, every vertex `v : Fin 7` admits an orientation with `HasKroneckerEulerPairing`.
       - In `E_7^`, a vertex `v : Fin 8` admits an orientation with `HasKroneckerEulerPairing`
         iff `v.val ≠ 7`; at the valence-1 vertex `v = 7` closest to the central node (`delta = 2`),
         every orientation yields Euler pairing `(-3, 1)` or `(1, -3)`.
       - In `E_8^`, a vertex `v : Fin 9` admits an orientation with `HasKroneckerEulerPairing`
         iff `v.val <= 5`; the three vertices `v in {6, 7, 8}` (`delta = 4, 2, 3`) are obstructed
         for every orientation.

    3. **Positive Quiver / Derived-Category Resolution via BGP / Weyl Reflections**:
       For every simply-laced untwisted affine diagram `D`, every simple reflection `s_u` is
       an involution preserving `cartanForm D` and fixing `delta`; for every adjacent pair `u ~ v`,
       `s_u (s_v e_u) = e_v`; consequently, along any adjacency path `p` from `u` to `v` in `D`,
       the explicit BGP reflection word `pathWeylWord p` is a Cartan-form isometry mapping
       `(e_u, delta - e_u)` exactly onto `(e_v, delta - e_v)` (and `vertexEmbed D u` onto
       `vertexEmbed D v`). In particular, in `E_7^` and `E_8^`, every obstructed vertex is
       explicitly conjugated by BGP reflections to the unobstructed extending vertex `0`
       (`delta_0 = 1`), recovering the vertex embedding `U_q^+(sl_2_hat) -> U_q^+(g_hat)`
       in the derived category `D^b(Rep(Q))` and in the 2-cocycle-normalized Ringel-Hall algebra. -/
theorem main :
    -- Part 1: General Euler/Cartan form, 2-cocycle discrepancy, and abelian obstruction
    (∀ (n : Nat) (D : AffineDiagram n) (ori : Orientation D),
      (∀ α β : Fin n → Int,
        eulerForm ori α β + eulerForm ori β α = cartanForm D α β) ∧
      (∀ (v : Fin n),
        (∀ a1 b1 a2 b2 : Int,
          vertexEmbed D v a1 b1 = vertexEmbed D v a2 b2 → a1 = a2 ∧ b1 = b2) ∧
        vertexEmbed D v 1 1 = deltaVec D ∧
        (∀ a1 b1 a2 b2 : Int,
          cartanForm D (vertexEmbed D v a1 b1) (vertexEmbed D v a2 b2) =
            kroneckerCartan a1 b1 a2 b2) ∧
        (∀ a1 b1 a2 b2 : Int,
          eulerForm ori (vertexEmbed D v a1 b1) (vertexEmbed D v a2 b2) -
            kroneckerEuler a1 b1 a2 b2 =
          (eulerForm ori (basisVec v) (deltaVec D) - 1) * (b1 * a2 - a1 * b2)) ∧
        (HasKroneckerEulerPairing ori v ↔
          outDeltaSum ori v = (D.delta v : Int) - 1 ∨
          outDeltaSum ori v = (D.delta v : Int) + 1) ∧
        (∀ (w : Fin n),
          (∀ u : Fin n, D.adj v u = true ↔ u = w) →
          2 ≤ D.delta v →
          ¬ HasKroneckerEulerPairing ori v ∧
          ∀ (homXY extXY homYX extYX : Nat),
            (homXY : Int) - (extXY : Int) =
              eulerForm ori (basisVec v) (fun i => deltaVec D i - basisVec v i) →
            (homYX : Int) - (extYX : Int) =
              eulerForm ori (fun i => deltaVec D i - basisVec v i) (basisVec v) →
            ¬ (homXY = 0 ∧ homYX = 0)))) ∧
    -- Part 2: Complete classification on E_6^, E_7^, E_8^
    (∃ (E6 : AffineDiagram 7) (E7 : AffineDiagram 8) (E8 : AffineDiagram 9),
      (E6.adj = adjE6Hat ∧ E6.delta = deltaE6Hat) ∧
      (E7.adj = adjE7Hat ∧ E7.delta = deltaE7Hat) ∧
      (E8.adj = adjE8Hat ∧ E8.delta = deltaE8Hat) ∧
      (∀ v : Fin 7, ∃ ori : Orientation E6, HasKroneckerEulerPairing ori v) ∧
      (∀ v : Fin 8, (∃ ori : Orientation E7, HasKroneckerEulerPairing ori v) ↔ v.val ≠ 7) ∧
      (∀ ori : Orientation E7,
        let e7 := basisVec (⟨7, by omega⟩ : Fin 8)
        let d7 := fun i => deltaVec E7 i - e7 i
        (eulerForm ori e7 d7 = -3 ∧ eulerForm ori d7 e7 = 1) ∨
        (eulerForm ori e7 d7 = 1 ∧ eulerForm ori d7 e7 = -3)) ∧
      (∀ v : Fin 9, (∃ ori : Orientation E8, HasKroneckerEulerPairing ori v) ↔ v.val ≤ 5)) ∧
    -- Part 3: Positive resolution via BGP / Weyl reflections along paths
    (∀ (n : Nat) (D : AffineDiagram n),
      (∀ (u : Fin n) (α β : Fin n → Int),
        weylReflect D u (weylReflect D u α) = α ∧
        cartanForm D (weylReflect D u α) (weylReflect D u β) = cartanForm D α β ∧
        weylReflect D u (deltaVec D) = deltaVec D) ∧
      (∀ (u v : Fin n), D.adj u v = true →
        weylReflect D u (weylReflect D v (basisVec u)) = basisVec v) ∧
      (∀ (u v : Fin n) (p : List (Fin n)),
        IsAdjPath D p → p.head? = some u → p.getLast? = some v →
        (∀ α β : Fin n → Int,
          cartanForm D (weylWord D (pathWeylWord p) α) (weylWord D (pathWeylWord p) β) =
            cartanForm D α β) ∧
        (∀ a b : Int,
          weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b))) ∧
    -- Part 4: Explicit BGP conjugation of all obstructed vertices in E_7^ and E_8^ to extending node 0
    (∀ (E7 : AffineDiagram 8), E7.adj = adjE7Hat → E7.delta = deltaE7Hat →
      ∃ w : List (Fin 8), ∀ a b : Int,
        weylWord E7 w (vertexEmbed E7 ⟨0, by omega⟩ a b) = vertexEmbed E7 ⟨7, by omega⟩ a b) ∧
    (∀ (E8 : AffineDiagram 9), E8.adj = adjE8Hat → E8.delta = deltaE8Hat →
      ∀ v : Fin 9, ∃ w : List (Fin 9), ∀ a b : Int,
        weylWord E8 w (vertexEmbed E8 ⟨0, by omega⟩ a b) = vertexEmbed E8 v a b) := by
  sorry

end OMA.S_mo_100747
