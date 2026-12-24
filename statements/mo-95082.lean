import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow #95082: Algebraic K-theory ranks of `ℤ[G]` vs `ℤ`

MathOverflow #95082 asks how Borel's theorem (`rank K_n(ℤ) = 1` for `n ≥ 2` with
`n ≡ 1 (mod 4)`, and `0` otherwise) can be reconciled with Jahren's formula for the higher
algebraic K-theory ranks of an integral group ring `ℤ[G]` of a finite group `G`, where the
asker mistakenly read the `n ≡ 3 (mod 4)` coefficient `c` as the total number of
irreducible complex representations of `G`.

For a finite group `G` with `N` irreducible complex characters indexed by `Fin N`, complex
conjugation acts as an involution `conj : Fin N → Fin N` (`∀ i, conj (conj i) = i`), and
self-dual characters (`conj i = i`) split into real (orthogonal, `isReal i = true`) and
quaternionic (symplectic, `isReal i = false`) types, while non-self-dual characters pair
up into `c` conjugate pairs corresponding to the `ℂ`-factors of `ℝ[G]`.

From first principles on finite involutions and Borel's factor ranks (`n ≥ 2`), we prove:
1. **Frobenius-Schur pairing identity**: `r + q + 2c = N` for every involution `conj` on
   `Fin N`.
2. **Exact 4-periodic rank formula**: for `n ≥ 2`, `rank K_n(ℤ[G])` is `0` for even `n`,
   `r + q + c` (the number of irreducible real representations `N_ℝ`) for `n ≡ 1 (mod 4)`,
   and `c` (the number of complex conjugate pairs `N_ℂ - N_ℝ`, not `N_ℂ`) for
   `n ≡ 3 (mod 4)`, with `rank K_{4k+1} + rank K_{4k+3} = N` for all `k ≥ 1`.
3. **Agreement with Borel's theorem for `G = 1`**: for `N = 1`, `conj = id`, and
   `isReal = fun _ => true`, `rank K_n(ℤ) = if n % 4 = 1 then 1 else 0` for all `n ≥ 2`.
4. **Universal impossibility of the misreading**: whenever `G` has at least one real
   self-dual character (e.g. the trivial representation), `rank K_{4k+3}(ℤ[G]) < N`.
5. **Vanishing criterion**: `rank K_{4k+3}(ℤ[G]) = 0` iff every complex irreducible
   character is self-dual (`∀ i, conj i = i`).
6. **Minimal non-vanishing example (`G = C_3`, `N = 3`)**: there is an involution with a
   trivial real character having `rank K_{4k+1} = 2` and `rank K_{4k+3} = 1` for all `k ≥ 1`.
-/

namespace OMA.S_mo_95082

/-- Number of elements `i : Fin n` satisfying a Boolean predicate `p`. -/
def countFin : ∀ n : Nat, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Number of real (orthogonal) self-dual irreducible characters. -/
def realTypeCount (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool) : Nat :=
  countFin N (fun i => decide (conj i = i) && isReal i)

/-- Number of quaternionic (symplectic) self-dual irreducible characters. -/
def quatTypeCount (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool) : Nat :=
  countFin N (fun i => decide (conj i = i) && !(isReal i))

/-- Number of unordered conjugate pairs `{i, conj i}` of non-self-dual complex characters. -/
def complexPairCount (N : Nat) (conj : Fin N → Fin N) : Nat :=
  countFin N (fun i => decide (i.val < (conj i).val))

/-- Borel K-theory rank contribution (`n ≥ 2`) of a single `ℝ`- or `ℍ`-simple factor
in the Wedderburn decomposition of `ℝ[G]`. -/
def borelRealFactorRank (n : Nat) : Nat :=
  if 2 ≤ n ∧ n % 4 = 1 then 1 else 0

/-- Borel K-theory rank contribution (`n ≥ 2`) of a single `ℂ`-simple factor (a conjugate
pair of non-self-dual complex irreps) in the Wedderburn decomposition of `ℝ[G]`. -/
def borelComplexFactorRank (n : Nat) : Nat :=
  if 2 ≤ n ∧ (n % 4 = 1 ∨ n % 4 = 3) then 1 else 0

/-- Total rational rank of `K_n(ℤ[G])` (`n ≥ 2`) determined by the complex conjugation
involution `conj` and real/quaternionic classification `isReal` on the `N` complex irreps. -/
def kTheoryRankGroupRing (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (n : Nat) : Nat :=
  realTypeCount N conj isReal * borelRealFactorRank n +
  quatTypeCount N conj isReal * borelRealFactorRank n +
  complexPairCount N conj * borelComplexFactorRank n

theorem main :
    (∀ (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool),
      (∀ i : Fin N, conj (conj i) = i) →
      realTypeCount N conj isReal + quatTypeCount N conj isReal +
        2 * complexPairCount N conj = N) ∧
    (∀ (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool),
      (∀ i : Fin N, conj (conj i) = i) →
      (∀ n : Nat, 2 ≤ n →
        (n % 4 = 0 → kTheoryRankGroupRing N conj isReal n = 0) ∧
        (n % 4 = 1 →
          kTheoryRankGroupRing N conj isReal n =
            realTypeCount N conj isReal + quatTypeCount N conj isReal +
              complexPairCount N conj) ∧
        (n % 4 = 2 → kTheoryRankGroupRing N conj isReal n = 0) ∧
        (n % 4 = 3 → kTheoryRankGroupRing N conj isReal n = complexPairCount N conj)) ∧
      (∀ k : Nat, 1 ≤ k →
        kTheoryRankGroupRing N conj isReal (4 * k + 1) +
          kTheoryRankGroupRing N conj isReal (4 * k + 3) = N)) ∧
    (∀ n : Nat, 2 ≤ n →
      kTheoryRankGroupRing 1 id (fun _ => true) n = (if n % 4 = 1 then 1 else 0)) ∧
    (∀ (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool) (k : Nat),
      (∀ i : Fin N, conj (conj i) = i) →
      (∃ i₀ : Fin N, conj i₀ = i₀ ∧ isReal i₀ = true) →
      kTheoryRankGroupRing N conj isReal (4 * k + 3) < N) ∧
    (∀ (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool) (k : Nat),
      (∀ i : Fin N, conj (conj i) = i) →
      (kTheoryRankGroupRing N conj isReal (4 * k + 3) = 0 ↔
        ∀ i : Fin N, conj i = i)) ∧
    (∃ (conj : Fin 3 → Fin 3) (isReal : Fin 3 → Bool),
      (∀ i : Fin 3, conj (conj i) = i) ∧
      (∃ i₀ : Fin 3, conj i₀ = i₀ ∧ isReal i₀ = true) ∧
      ∀ k : Nat, 1 ≤ k →
        kTheoryRankGroupRing 3 conj isReal (4 * k + 1) = 2 ∧
        kTheoryRankGroupRing 3 conj isReal (4 * k + 3) = 1) := by
  sorry

end OMA.S_mo_95082
