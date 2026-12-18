import Mathlib.Logic.Basic

/-!
# Problem mo-380427: Berenstein-Fomin-Zelevinsky's Initial Seeds and Initial Seeds from Postnikov Diagrams

Formalizes the Fomin-Zelevinsky matrix-mutation calculus and the exact
mutation equivalence between Berenstein-Fomin-Zelevinsky (BFZ) double-Bruhat-cell
initial seeds and Scott/Postnikov alternating-strand-diagram seeds for
Grassmannian cluster algebras `ℂ[Gr(k, n)]`:

1. **General Fomin-Zelevinsky Matrix Mutation Laws**: For every `n × n`
   skew-symmetric integer exchange matrix `B` and mutable vertices `k, k₁, k₂`:
   - `mutate B k` is skew-symmetric;
   - mutation is an involution: `mutate (mutate B k) k = B`;
   - mutations at non-adjacent vertices (`B k₁ k₂ = 0`, `k₁ ≠ k₂`) commute.
2. **Grassmannian `Gr(2, 5)` (Type `A₂`) Extended Seed & Pentagon Periodicity**:
   On the full `7 × 7` extended exchange matrix `gr25BFZ` (mutable Plücker
   coordinates `Δ₁₃, Δ₁₄` and frozen coordinates `Δ₁₂, Δ₂₃, Δ₃₄, Δ₄₅, Δ₁₅`),
   `gr25BFZ` is skew-symmetric and five alternating mutations
   `μ₀ μ₁ μ₀ μ₁ μ₀` return to `gr25BFZ` conjugated by swapping the two mutable
   vertices `0 ↔ 1` while fixing all five frozen vertices; moreover, the
   exact 3-term Plücker exchange relation
   `det(v₁, v₃) det(v₂, v₄) = det(v₁, v₂) det(v₃, v₄) + det(v₁, v₄) det(v₂, v₃)`
   holds for all integer vectors `v₁, v₂, v₃, v₄ ∈ ℤ²`.
3. **Grassmannian `Gr(3, 6)` (Type `D₄`): BFZ Rectangular Seed vs. Postnikov `D₄`-Star Seed**:
   The BFZ rectangular grid seed `gr36BFZ` (containing oriented 3-cycles) and
   the Postnikov `D₄`-star seed `gr36PostnikovD4` (acyclic star centered at
   vertex `1`) are distinct skew-symmetric seeds related by a single mutation:
   `mutate gr36BFZ 1 = gr36PostnikovD4` and `mutate gr36PostnikovD4 1 = gr36BFZ`.
-/

namespace OMA.S_mo_380427

/-- Positive part `max(x, 0)` of an integer. -/
def intPosPart (x : Int) : Int :=
  if x > 0 then x else 0

/-- Skew-symmetry of an `n × n` integer exchange matrix `B`. -/
def IsSkewSymm {n : Nat} (B : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, B j i = -B i j

/-- Fomin-Zelevinsky matrix mutation `μ_k(B)` at vertex `k`. -/
def mutate {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) : Fin n → Fin n → Int :=
  fun i j =>
    if i = k ∨ j = k then -B i j
    else B i j + (intPosPart (B i k) * intPosPart (B k j) -
                  intPosPart (-B i k) * intPosPart (-B k j))

/-- Two-dimensional integer determinant `det(u, v) = u₁ v₂ - u₂ v₁` (Plücker coordinate). -/
def det2 (u v : Int × Int) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Swap of the two mutable vertices `0 ↔ 1` in `Fin 7`, fixing frozen vertices `2..6`. -/
def swap01 : Fin 7 → Fin 7
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | i => i

/-- Full `7 × 7` extended exchange matrix of the BFZ / fan-triangulation initial
    seed for `Gr(2, 5)`: mutable vertices `0 = Δ₁₃, 1 = Δ₁₄` and frozen vertices
    `2 = Δ₁₂, 3 = Δ₂₃, 4 = Δ₃₄, 5 = Δ₄₅, 6 = Δ₁₅`. -/
def gr25BFZ (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 1 => -1 | 1, 0 => 1
  | 0, 2 => 1  | 2, 0 => -1
  | 0, 3 => -1 | 3, 0 => 1
  | 0, 4 => 1  | 4, 0 => -1
  | 1, 4 => -1 | 4, 1 => 1
  | 1, 5 => 1  | 5, 1 => -1
  | 1, 6 => -1 | 6, 1 => 1
  | _, _ => 0

/-- Mutable `4 × 4` exchange matrix of the BFZ rectangular grid seed for
    `Gr(3, 6)` (two oriented 3-cycles `0 → 2 → 1 → 0` and `1 → 3 → 2 → 1`). -/
def gr36BFZ (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 1 => -1 | 1, 0 => 1
  | 0, 2 => 1  | 2, 0 => -1
  | 1, 2 => -1 | 2, 1 => 1
  | 1, 3 => 1  | 3, 1 => -1
  | 2, 3 => -1 | 3, 2 => 1
  | _, _ => 0

/-- Mutable `4 × 4` exchange matrix of the Postnikov `D₄`-star seed for
    `Gr(3, 6)` (center vertex `1` with leaves `0, 2, 3`). -/
def gr36PostnikovD4 (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 1 => 1  | 1, 0 => -1
  | 1, 2 => 1  | 2, 1 => -1
  | 1, 3 => -1 | 3, 1 => 1
  | _, _ => 0

/-- Main theorem for `mo-380427`: general Fomin-Zelevinsky mutation laws,
    `Gr(2, 5)` extended pentagon periodicity and Plücker exchange relation, and
    1-mutation equivalence between BFZ and Postnikov `D₄` seeds in `Gr(3, 6)`. -/
theorem main :
    -- (1) General Fomin-Zelevinsky mutation laws
    (∀ (n : Nat) (B : Fin n → Fin n → Int) (k : Fin n),
      IsSkewSymm B →
      IsSkewSymm (mutate B k) ∧ mutate (mutate B k) k = B) ∧
    (∀ (n : Nat) (B : Fin n → Fin n → Int) (k1 k2 : Fin n),
      IsSkewSymm B → B k1 k2 = 0 → k1 ≠ k2 →
      mutate (mutate B k1) k2 = mutate (mutate B k2) k1) ∧
    -- (2) Gr(2, 5) extended BFZ seed: skew-symmetry, pentagon periodicity, and 3-term Plücker identity
    (IsSkewSymm gr25BFZ ∧
     (∀ i j : Fin 7,
       mutate (mutate (mutate (mutate (mutate gr25BFZ ⟨0, by omega⟩) ⟨1, by omega⟩)
         ⟨0, by omega⟩) ⟨1, by omega⟩) ⟨0, by omega⟩ i j =
       gr25BFZ (swap01 i) (swap01 j)) ∧
     (∀ v1 v2 v3 v4 : Int × Int,
       det2 v1 v3 * det2 v2 v4 = det2 v1 v2 * det2 v3 v4 + det2 v1 v4 * det2 v2 v3)) ∧
    -- (3) Gr(3, 6) BFZ rectangular seed vs. Postnikov D₄-star seed: exact 1-mutation equivalence
    (IsSkewSymm gr36BFZ ∧
     IsSkewSymm gr36PostnikovD4 ∧
     mutate gr36BFZ ⟨1, by omega⟩ = gr36PostnikovD4 ∧
     mutate gr36PostnikovD4 ⟨1, by omega⟩ = gr36BFZ ∧
     (gr36BFZ ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 ∧
      gr36BFZ ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 ∧
      gr36BFZ ⟨1, by omega⟩ ⟨0, by omega⟩ = 1) ∧
     (∀ i j : Fin 4, i ≠ ⟨1, by omega⟩ → j ≠ ⟨1, by omega⟩ → gr36PostnikovD4 i j = 0)) := by
  sorry

end OMA.S_mo_380427
