import Mathlib.Logic.Basic

/-!
# Problem mo-353169: Full automorphism group of a Bruhat-Tits building

For a semisimple algebraic group `G` over a non-archimedean local field `K`, we
formalize from first principles the structural relationship between `G(K)` and
the full type-preserving automorphism group `Aut⁺(B(G))` of its Bruhat-Tits
building, together with the exact dichotomy governing when `G(K)` is an open
subgroup:

1. **Rank-1 Bruhat-Tits tree `T_{q+1}` (non-openness via local independence)**:
   Modeling `T_{q+1}` concretely as reduced paths from a base vertex `[]` with
   bipartite type `length % 2`, adjacency `IsAdj`, and boundary ends `IsEnd`,
   we construct for every `q ≥ 2` and every radius `R ≥ 1` an explicit
   single-branch involution `flipAt R` that is a type-preserving automorphism of
   `T_{q+1}` fixing the entire `R`-ball pointwise, acting nontrivially at depth
   `R + 1`, and fixing at least three pairwise distinct boundary ends while
   moving a fourth end.
2. **Projective rigidity of `PGL₂(ℚ)` on `ℙ¹(ℚ)`**: Any invertible `2×2` integer
   matrix fixing three pairwise projectively distinct points of `ℙ¹(ℚ)` is a
   nonzero scalar matrix and fixes all of `ℙ¹(ℚ)`. Combined with (1), no
   boundary-compatible embedding of `PGL₂⁺(K)` can contain any basic open
   neighborhood `Fix(B(v₀, R))` in `Aut⁺(T_{q+1})`.
3. **Quantitative sphere-size and congruence-kernel gap**: The explicit list
   `sphereVerts q R` enumerates all vertices of `T_{q+1}` at distance `R` with
   exact cardinality `(q + 1) * q ^ (R - 1)` for `R ≥ 1`, and for every `p ≥ 2`
   and `R ≥ 2` the local ball-stabilizer action order `(p!)^|S(v₀, R)|` strictly
   exceeds the congruence kernel order `p^3` (and for `p ≥ 5`, already at `R = 1`,
   `(p + 1)! > p(p² - 1)`).
4. **Higher-rank `Aut(K)` dichotomy (char `0` vs. char `p`)**:
   - Every ring endomorphism of `ℚ` is the identity (underlying `Aut(ℚ_p) = {1}`
     and hence openness of `G(K)` in `Aut⁺(B(G))` when `rank_K(G) ≥ 2` and
     `char(K) = 0`).
   - In contrast, for every `p ≥ 2` and every congruence depth `k ≥ 2`, the
     substitution `t ↦ t + t^k` defines an explicit ring automorphism of the
     truncated power series ring `(ℤ/pℤ)[t]/(t^{k+1})` that is the identity
     modulo `t^k` while moving `t` nontrivially modulo `t^{k+1}`.
-/

namespace OMA.S_mo_353169

/-- Validity of a vertex in the rooted `(q + 1)`-regular Bruhat-Tits tree `T_{q+1}`,
encoded as a reduced path from the base vertex `[]`: the first branch lies in
`{0, ..., q}` and every subsequent branch lies in `{0, ..., q - 1}`. -/
def IsTreeVertex (q : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a < q + 1 ∧ ∀ x ∈ rest, x < q

/-- Bipartite type of a vertex in `T_{q+1}` (distance modulo `2` from the root). -/
def vertexType (v : List Nat) : Nat := v.length % 2

/-- Parent-child relation in `T_{q+1}`. -/
def IsChild (q : Nat) (u v : List Nat) : Prop :=
  IsTreeVertex q u ∧ IsTreeVertex q v ∧ ∃ c : Nat, v = u ++ [c]

/-- Undirected adjacency in `T_{q+1}`. -/
def IsAdj (q : Nat) (u v : List Nat) : Prop :=
  IsChild q u v ∨ IsChild q v u

/-- Single-branch swap at depth `R`: leaves all vertices outside the subtree
rooted at `List.replicate R 0` fixed, and swaps the first two children (`0 ↔ 1`)
at depth `R`. -/
def flipAt : Nat → List Nat → List Nat
  | 0, 0 :: rest => 1 :: rest
  | 0, 1 :: rest => 0 :: rest
  | 0, rest => rest
  | k + 1, 0 :: rest => 0 :: flipAt k rest
  | _ + 1, rest => rest

/-- A boundary end of `T_{q+1}` encoded as an infinite ray from the root. -/
def IsEnd (q : Nat) (ξ : Nat → Nat) : Prop :=
  ξ 0 < q + 1 ∧ ∀ i : Nat, 1 ≤ i → ξ i < q

/-- Boolean check that an end `ξ` starts with `R` zeros (`ξ 0 = ... = ξ (R - 1) = 0`). -/
def allZeroBefore : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, ξ => decide (ξ k = 0) && allZeroBefore k ξ

/-- Induced action of `flipAt R` on boundary ends of `T_{q+1}`. -/
def flipEnd (R : Nat) (ξ : Nat → Nat) : Nat → Nat :=
  fun i =>
    if i = R ∧ allZeroBefore R ξ = true then
      if ξ R = 0 then 1 else if ξ R = 1 then 0 else ξ R
    else ξ i

/-- Homogeneous coordinates for a point of `ℙ¹(ℚ)` (represented by an integer pair). -/
abbrev P1Pt := Int × Int

/-- Projective equivalence `[x₁ : y₁] = [x₂ : y₂]` in `ℙ¹(ℚ)`. -/
def P1Eq (P Q : P1Pt) : Prop := P.1 * Q.2 = Q.1 * P.2

/-- A `2×2` integer matrix `(a, b, c, d)` acting on homogeneous coordinates. -/
abbrev IntMat2 := Int × Int × Int × Int

/-- Determinant `a*d - b*c` of a `2×2` integer matrix. -/
def intMat2Det (M : IntMat2) : Int := M.1 * M.2.2.2 - M.2.1 * M.2.2.1

/-- Action of a `2×2` integer matrix on homogeneous coordinates in `ℙ¹(ℚ)`. -/
def pgl2Act (M : IntMat2) (P : P1Pt) : P1Pt :=
  (M.1 * P.1 + M.2.1 * P.2, M.2.2.1 * P.1 + M.2.2.2 * P.2)

/-- Explicit enumeration of the sphere `S(v₀, R)` of all vertices at distance `R`
from the root in `T_{q+1}`. -/
def sphereVerts (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => (List.range (q + 1)).map (fun a => [a])
  | R + 2 => (sphereVerts q (R + 1)).flatMap (fun v => (List.range q).map (fun c => v ++ [c]))

/-- Standard factorial on `Nat`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Cauchy product modulo `p` for truncated formal power series `f, g : Nat → Int`. -/
def seriesMul (p : Nat) (f g : Nat → Int) (n : Nat) : Int :=
  ((List.range (n + 1)).foldl (fun acc i => acc + f i * g (n - i)) 0) % (p : Int)

/-- Pointwise addition modulo `p` for truncated formal power series. -/
def seriesAdd (p : Nat) (f g : Nat → Int) (n : Nat) : Int :=
  (f n + g n) % (p : Int)

/-- Congruence-level-`k` substitution `t ↦ t + c*t^k` modulo `(p, t^{k+1})`
(valid for `k ≥ 2`, acting on coefficients `0 ≤ n ≤ k`). -/
def seriesSubst (p k : Nat) (c : Int) (f : Nat → Int) (n : Nat) : Int :=
  (if n = k then f k + c * f 1 else f n) % (p : Int)

/-- Congruence of two power series modulo `(p, t^N)`. -/
def SeriesEqMod (p N : Nat) (f g : Nat → Int) : Prop :=
  ∀ n : Nat, n < N → f n % (p : Int) = g n % (p : Int)

/-- The indeterminate `t` as a formal power series. -/
def seriesT (n : Nat) : Int := if n = 1 then 1 else 0

theorem main :
    -- (1) Rank-1 Bruhat-Tits tree `T_{q+1}`: for every `q ≥ 2` and `R ≥ 1`, `flipAt R`
    -- is an involutive, type-preserving automorphism fixing the entire `R`-ball,
    -- acting nontrivially at depth `R + 1`, and fixing 3 distinct boundary ends
    -- while moving a 4th end.
    (∀ q R : Nat, 2 ≤ q → 1 ≤ R →
      (∀ v, flipAt R (flipAt R v) = v) ∧
      (∀ v, vertexType (flipAt R v) = vertexType v) ∧
      (∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt R v)) ∧
      (∀ u v, IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v)) ∧
      (∀ v, v.length ≤ R → flipAt R v = v) ∧
      (IsTreeVertex q (List.replicate R 0 ++ [0]) ∧
       flipAt R (List.replicate R 0 ++ [0]) ≠ List.replicate R 0 ++ [0]) ∧
      (∃ ξ₁ ξ₂ ξ₃ ξ₄ : Nat → Nat,
        IsEnd q ξ₁ ∧ IsEnd q ξ₂ ∧ IsEnd q ξ₃ ∧ IsEnd q ξ₄ ∧
        ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃ ∧
        flipEnd R ξ₁ = ξ₁ ∧ flipEnd R ξ₂ = ξ₂ ∧ flipEnd R ξ₃ = ξ₃ ∧
        flipEnd R ξ₄ ≠ ξ₄)) ∧
    -- (2) Projective rigidity of `PGL₂(ℚ)`: any invertible `2×2` integer matrix
    -- fixing 3 pairwise projectively distinct points of `ℙ¹(ℚ)` is scalar and
    -- acts trivially on all of `ℙ¹(ℚ)`.
    (∀ M : IntMat2, intMat2Det M ≠ 0 →
      ∀ P₁ P₂ P₃ : P1Pt,
        ¬ P1Eq P₁ P₂ → ¬ P1Eq P₁ P₃ → ¬ P1Eq P₂ P₃ →
        P1Eq (pgl2Act M P₁) P₁ → P1Eq (pgl2Act M P₂) P₂ → P1Eq (pgl2Act M P₃) P₃ →
        (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
        ∀ P : P1Pt, P1Eq (pgl2Act M P) P) ∧
    -- (3) Exact sphere enumeration and quantitative gap between ball-stabilizer
    -- local action `(p!)^|S(v₀, R)|` and congruence kernel `p³`.
    (∀ q R : Nat, ∀ v : List Nat,
      v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R) ∧
    (∀ q R : Nat, 1 ≤ R → (sphereVerts q R).length = (q + 1) * q ^ (R - 1)) ∧
    (∀ p R : Nat, 2 ≤ p → 2 ≤ R → p ^ 3 < (natFact p) ^ (sphereVerts p R).length) ∧
    (∀ p : Nat, 5 ≤ p → p * (p * p - 1) < natFact (p + 1)) ∧
    -- (4a) Characteristic 0 field rigidity: every ring endomorphism of `ℚ` is `id`.
    (∀ σ : Rat → Rat,
      σ 0 = 0 → σ 1 = 1 →
      (∀ x y : Rat, σ (x + y) = σ x + σ y) →
      (∀ x y : Rat, σ (x * y) = σ x * σ y) →
      ∀ x : Rat, σ x = x) ∧
    -- (4b) Positive-characteristic non-rigidity: for every `p ≥ 2` and `k ≥ 2`,
    -- `t ↦ t + t^k` is a ring automorphism of `(ℤ/pℤ)[t]/(t^{k+1})` that is
    -- congruent to the identity mod `t^k` yet nontrivial mod `t^{k+1}`.
    (∀ p k : Nat, 2 ≤ p → 2 ≤ k →
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesAdd p f g))
          (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesMul p f g))
          (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f : Nat → Int,
        SeriesEqMod p (k + 1) (seriesSubst p k (-1) (seriesSubst p k 1 f)) f ∧
        SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesSubst p k (-1) f)) f) ∧
      (∀ f : Nat → Int, SeriesEqMod p k (seriesSubst p k 1 f) f) ∧
      ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT) := by
  sorry

end OMA.S_mo_353169
