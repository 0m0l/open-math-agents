import Mathlib.Logic.Basic

/-!
# 2-cells in the configuration space Conf_n(ℂ) (MO 183113)

The Fox-Neuwirth / Fuks cell decomposition of the unordered configuration space
`Conf_n(ℂ) = (ℂ^n \ Δ) / S_n` stratifies configurations by ordering the `n`
points lexicographically by `(Re z, Im z)` and recording the subset
`S ⊆ Fin (n - 1)` of adjacent indices where `Re z_i = Re z_{i+1}`.
In the dual Fuks CW complex (homotopy equivalent to `Conf_n(ℂ)`), cells of
dimension `d` correspond to subsets `S : Fin (n - 1) → Bool` of cardinality `d`:
- There is a unique 0-cell (`S = ∅`).
- There are `n - 1` 1-cells (`S = {i}`), giving the Artin generators `σ_1, ..., σ_{n-1}`.
- There are `C(n - 1, 2)` 2-cells (`S = {i, j}` with `i < j`), which split
  exhaustively into two types:
  * `n - 2` adjacent pairs (`j = i + 1`, three collinear vertical points),
    whose hexagonal boundary gives the braid relation `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}`.
  * `C(n - 2, 2)` non-adjacent pairs (`j ≥ i + 2`, two separate vertical pairs),
    whose square boundary gives far commutativity `σ_i σ_j = σ_j σ_i`.
Since `π_1` of a CW complex depends only on its 2-skeleton, this explains why
the Artin presentation of the braid group `B_n` has precisely these two families
of relations and no others.
-/

namespace OMA.S_mo_183113

/-- Strict lexicographic order on planar coordinates `(Re z, Im z) ∈ ℤ × ℤ ⊂ ℂ`. -/
def lexLt (p q : Int × Int) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Canonical lexicographically ordered representative of an unordered
configuration of `n` distinct points in `ℤ × ℤ ⊂ ℂ`. -/
structure LexConfig (n : Nat) where
  pts : Fin n → Int × Int
  strictlyOrdered : ∀ i j : Fin n, i.1 < j.1 → lexLt (pts i) (pts j)

/-- The Fox-Neuwirth vertical-coincidence cell `S : Fin (n - 1) → Bool`
associated to a configuration `z`: `S i = true` iff `Re(z_i) = Re(z_{i+1})`. -/
def fnStratum {n : Nat} (z : LexConfig n) (i : Fin (n - 1)) : Bool :=
  have hi : i.1 < n := Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)
  have hi1 : i.1 + 1 < n := by
    have h := i.2
    omega
  decide ((z.pts ⟨i.1, hi⟩).1 = (z.pts ⟨i.1 + 1, hi1⟩).1)

/-- Number of `true` entries of `S : Fin m → Bool` among indices `< k`. -/
def countPrefix {m : Nat} (S : Fin m → Bool) : (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countPrefix S k (Nat.le_of_succ_le hk) +
      if S ⟨k, hk⟩ then 1 else 0

/-- Dual cell dimension `|S|` in the Fox-Neuwirth / Fuks CW complex of `Conf_n(ℂ)`. -/
def cellDim {n : Nat} (S : Fin (n - 1) → Bool) : Nat :=
  countPrefix S (n - 1) (Nat.le_refl (n - 1))

/-- The `i`-th 1-cell `S = {i}` corresponding to the Artin generator `σ_i`. -/
def oneCell (n : Nat) (i : Fin (n - 1)) : Fin (n - 1) → Bool :=
  fun k => decide (k = i)

/-- The 2-cell `S = {i, j}` corresponding to simultaneous vertical coincidences
at indices `i` and `j`. -/
def twoCell (n : Nat) (i j : Fin (n - 1)) : Fin (n - 1) → Bool :=
  fun k => decide (k = i ∨ k = j)

/-- Signed letters in the free group on the `n - 1` 1-cells `σ_1, ..., σ_{n-1}`. -/
inductive Letter (n : Nat) where
  | pos (i : Fin (n - 1))
  | neg (i : Fin (n - 1))

/-- Words in the 1-skeleton fundamental group `F_{n-1}`. -/
abbrev Word (n : Nat) := List (Letter n)

/-- The two exhaustive geometric types of 2-cells in the Fuks CW complex. -/
inductive TwoCellType where
  | braid
  | farComm

/-- Classification of a 2-cell `(i, j)` with `i < j`: adjacent (`j = i + 1`)
gives a braid hexagon, non-adjacent (`j ≥ i + 2`) gives a commutativity square. -/
def classifyTwoCell {n : Nat} (i j : Fin (n - 1)) : TwoCellType :=
  if j.1 = i.1 + 1 then TwoCellType.braid else TwoCellType.farComm

/-- Attaching boundary word `∂_2(e_{i,j})` of the 2-cell `(i, j)` in the 1-skeleton:
- `σ_i σ_j σ_i σ_j⁻¹ σ_i⁻¹ σ_j⁻¹` for `j = i + 1` (braid relation),
- `σ_i σ_j σ_i⁻¹ σ_j⁻¹` for `j ≥ i + 2` (far commutativity). -/
def boundaryWord {n : Nat} (i j : Fin (n - 1)) : Word n :=
  if j.1 = i.1 + 1 then
    [Letter.pos i, Letter.pos j, Letter.pos i,
     Letter.neg j, Letter.neg i, Letter.neg j]
  else
    [Letter.pos i, Letter.pos j, Letter.neg i, Letter.neg j]

/-- Total exponent sum (image in `H_1(Conf_n(ℂ)) ≅ ℤ`) of a 1-skeleton word. -/
def expSum {n : Nat} : Word n → Int
  | [] => 0
  | Letter.pos _ :: w => expSum w + 1
  | Letter.neg _ :: w => expSum w - 1

/-- Binomial coefficient `C(m, 2) = m * (m - 1) / 2`. -/
def choose2 (m : Nat) : Nat :=
  m * (m - 1) / 2

/-- Explicit Fox-Neuwirth / Fuks cell decomposition of `Conf_n(ℂ)` and
classification of its 0-, 1-, and 2-cells explaining the Artin presentation:
1. Every combinatorial cell `S : Fin (n - 1) → Bool` is realized by a
   configuration in `Conf_n(ℂ)`.
2. There is a unique 0-cell (`cellDim S = 0 ↔ S = const false`).
3. The 1-cells are in bijection with `Fin (n - 1)` (the Artin generators).
4. The 2-cells are in bijection with ordered pairs `i < j` in `Fin (n - 1)`.
5. Every 2-cell `(i, j)` (`i < j`) is exhaustively either a braid hexagon
   (`j = i + 1`, length 6) or a far-commutativity square (`j ≥ i + 2`, length 4),
   and every 2-cell boundary has exponent sum `0`.
6. For `n ≥ 2`, the counts of braid and far-commutativity 2-cells sum to
   `C(n - 1, 2)`: `(n - 2) + choose2 (n - 2) = choose2 (n - 1)`. -/
theorem main :
    (∀ (n : Nat) (S : Fin (n - 1) → Bool), ∃ z : LexConfig n, fnStratum z = S) ∧
    (∀ (n : Nat) (S : Fin (n - 1) → Bool), cellDim S = 0 ↔ S = fun _ => false) ∧
    (∀ (n : Nat) (S : Fin (n - 1) → Bool), cellDim S = 1 ↔ ∃ i : Fin (n - 1), S = oneCell n i) ∧
    (∀ (n : Nat) (i j : Fin (n - 1)), oneCell n i = oneCell n j → i = j) ∧
    (∀ (n : Nat) (S : Fin (n - 1) → Bool),
      cellDim S = 2 ↔ ∃ i j : Fin (n - 1), i.1 < j.1 ∧ S = twoCell n i j) ∧
    (∀ (n : Nat) (i₁ j₁ i₂ j₂ : Fin (n - 1)),
      i₁.1 < j₁.1 → i₂.1 < j₂.1 → twoCell n i₁ j₁ = twoCell n i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
    (∀ (n : Nat) (i j : Fin (n - 1)), i.1 < j.1 →
      ((j.1 = i.1 + 1 ∧ classifyTwoCell i j = TwoCellType.braid ∧ (boundaryWord i j).length = 6) ∨
       (i.1 + 2 ≤ j.1 ∧ classifyTwoCell i j = TwoCellType.farComm ∧ (boundaryWord i j).length = 4)) ∧
      expSum (boundaryWord i j) = 0) ∧
    (∀ n : Nat, 2 ≤ n → (n - 2) + choose2 (n - 2) = choose2 (n - 1)) := by
  sorry

end OMA.S_mo_183113
