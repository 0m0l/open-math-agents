import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_388683

/-!
# Hurwitz numbers and `t`-cores (`mo-388683`)

Formalizes the combinatorial and algebraic identities underlying MathOverflow 388683 on the
`t`-core Hurwitz generating function `H_t(x; q) = 1 + ∑_{t-cores λ ≠ ∅} q^{|λ|} exp(x ν_T(λ))`:
- Conjugation involution on partitions, invariance of `t`-cores under conjugation, and
  antisymmetry `ν_T(λ') = -ν_T(λ)` (hence vanishing on self-conjugate partitions).
- Exact `3`-core preservation and `k`-fold iteration formulas for the operator
  `ρ(λ) = (λ₁ + 2, λ₁, …, λ_ℓ)` governing the `3`-core generating function `H_3(x; q)`,
  together with the exact `D_±(a, k)` and `U_±(a, k)` specializations on self-conjugate `3`-cores.
- The staircase `2`-core family (`ν_T = 0`, size `m(m+1)/2`) and a non-degenerate separating
  witness `ρ([1]) = [3, 1]` (`3`-core with `ν_T = 2 > 0`, not a `2`-core).
-/

/-- Weakly decreasing predicate on a list of natural numbers. -/
def IsAntitone : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ a ∧ IsAntitone (b :: rest)

/-- A valid integer partition: positive parts in weakly decreasing order. -/
def IsValidPart (ps : List Nat) : Prop :=
  (∀ p ∈ ps, 0 < p) ∧ IsAntitone ps

/-- Size `|λ| = ∑ λ_i` of a partition. -/
def size (ps : List Nat) : Nat :=
  ps.sum

/-- First (largest) part `λ₁` of a partition (`0` for the empty partition). -/
def firstPart (ps : List Nat) : Nat :=
  ps.headD 0

/-- Column length `λ'_j` (for `1`-indexed `j ≥ 1`): number of parts `≥ j`. -/
def colLen (ps : List Nat) (j : Nat) : Nat :=
  (ps.filter (fun p => decide (j ≤ p))).length

/-- Conjugate (transpose) partition `λ'`. -/
def conjParts (ps : List Nat) : List Nat :=
  (List.range (firstPart ps)).map (fun k => colLen ps (k + 1))

/-- Hook length of box `(i, j)` (`0`-indexed) in the Young diagram of `ps`. -/
def hookLen (ps : List Nat) (i j : Nat) : Nat :=
  (ps.getD i 0 - (j + 1)) + (colLen ps (j + 1) - (i + 1)) + 1

/-- `ps` is a `t`-core: no box in its Young diagram has hook length divisible by `t`. -/
def IsTCore (t : Nat) (ps : List Nat) : Prop :=
  ∀ i j, i < ps.length → j < ps.getD i 0 → ¬ (t ∣ hookLen ps i j)

/-- `η(λ) = ∑_i C(λ_i, 2)`. -/
def eta (ps : List Nat) : Nat :=
  (ps.map (fun p => p * (p - 1) / 2)).sum

/-- Normalized transposition character ratio (content sum) `ν_T(λ) = η(λ) - η(λ')`. -/
def nuT (ps : List Nat) : Int :=
  (eta ps : Int) - (eta (conjParts ps) : Int)

/-- The `3`-core raising operator `ρ(λ) = (λ₁ + 2) :: λ`. -/
def rho (ps : List Nat) : List Nat :=
  (firstPart ps + 2) :: ps

/-- `k`-fold iteration `ρ^k(λ)`. -/
def rhoIter : Nat → List Nat → List Nat
  | 0, ps => ps
  | k + 1, ps => rho (rhoIter k ps)

/-- Staircase partition `δ_m = (m, m-1, …, 1)`. -/
def staircase : Nat → List Nat
  | 0 => []
  | m + 1 => (m + 1) :: staircase m

/-- Main theorem for `mo-388683` (*Hurwitz numbers and `t`-cores*):
1. Conjugation involution, `t`-core invariance, and `ν_T` antisymmetry (`ν_T(λ') = -ν_T(λ)`).
2. `3`-core invariance of `ρ^k`, exact `k`-fold size and `6 ν_T(ρ^k(λ))` formulas, and
   exact `D_+(a, k), U_+(a, k)` and `D_-(a, k), U_-(a, k)` specializations on self-conjugate `3`-cores.
3. Every staircase partition `δ_m` is a valid self-conjugate `2`-core of size `m(m+1)/2` with `ν_T = 0`.
4. Non-degenerate separating witness: `ρ([1]) = [3, 1]` is a valid `3`-core with `ν_T = 2 ≠ 0`
   that is not a `2`-core. -/
theorem main :
    (∀ ps : List Nat, IsValidPart ps →
      IsValidPart (conjParts ps) ∧
      size (conjParts ps) = size ps ∧
      conjParts (conjParts ps) = ps ∧
      nuT (conjParts ps) = -nuT ps ∧
      (conjParts ps = ps → nuT ps = 0) ∧
      (∀ t : Nat, IsTCore t (conjParts ps) ↔ IsTCore t ps))
    ∧
    (∀ (ps : List Nat) (k : Nat), IsValidPart ps →
      IsValidPart (rhoIter k ps) ∧
      (IsTCore 3 (rhoIter k ps) ↔ IsTCore 3 ps) ∧
      size (rhoIter k ps) = size ps + k * firstPart ps + k * (k + 1) ∧
      6 * nuT (rhoIter k ps) =
        6 * nuT ps - 6 * (k : Int) * (size ps : Int) +
        3 * (k : Int) * (firstPart ps : Int) * (firstPart ps : Int) +
        3 * (k : Int) * ((k : Int) + 2) * (firstPart ps : Int) +
        (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1) ∧
      (∀ a : Nat, 1 ≤ a → conjParts ps = ps →
        size ps = a * (3 * a - 2) → firstPart ps = 3 * a - 2 →
        size (rhoIter k ps) = a * (3 * a - 2) + (3 * a - 1) * k + k * k ∧
        6 * nuT (rhoIter k ps) =
          3 * ((a : Int) - 2) * (3 * (a : Int) - 2) * (k : Int) +
          3 * (3 * (a : Int) - 2) * (k : Int) * ((k : Int) + 2) +
          (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1)) ∧
      (∀ a : Nat, conjParts ps = ps →
        size ps = a * (3 * a + 2) → firstPart ps = 3 * a →
        size (rhoIter k ps) = a * (3 * a + 2) + (3 * a + 1) * k + k * k ∧
        6 * nuT (rhoIter k ps) =
          3 * (a : Int) * (3 * (a : Int) - 4) * (k : Int) +
          9 * (a : Int) * (k : Int) * ((k : Int) + 2) +
          (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1)))
    ∧
    (∀ m : Nat,
      IsValidPart (staircase m) ∧
      conjParts (staircase m) = staircase m ∧
      IsTCore 2 (staircase m) ∧
      2 * size (staircase m) = m * (m + 1) ∧
      nuT (staircase m) = 0)
    ∧
    (IsValidPart (rho [1]) ∧
      IsTCore 3 (rho [1]) ∧
      nuT (rho [1]) = 2 ∧
      ¬ IsTCore 2 (rho [1])) := by
  sorry

end OMA.S_mo_388683
