import Mathlib

/-!
# Merel's Uniform Torsion Bound: `X_1(N)` Equivalence, Weil-Pairing Degree Bound, and Mazur's 15 Groups

Source: https://mathoverflow.net/q/374605 (question body stating Merel's
theorem `|E_tors(K)| ≤ N(d)` for all `[K:Q] ≤ d` and `E/K`; comments `[0]`
noting the equivalence with non-cuspidal points on `X_1(N)` and `X_1(M, N)`).

This statement formalizes four exact algebraic/number-theoretic pillars
around Merel's theorem and torsion subgroups of elliptic curves:

1. Exact equivalence between a uniform bound on `|E_tors(K)|` and a uniform
   bound on point orders (for any two-generated torsion structure
   `Z/MZ × Z/NZ` with `M ∣ N`):
   `M * N ≤ B → N ≤ B` and `N ≤ B → M * N ≤ B^2`.
2. Weil-pairing cyclotomic degree constraint (governing the `X_1(M, N)` level
   in comment `[0]`): for every `M ≥ 1`,
   - `Nat.totient M = 1 ↔ M = 1 ∨ M = 2` (`d = 1`, `K = Q`),
   - `Nat.totient M ≤ 2 ↔ M ∈ {1, 2, 3, 4, 6}` (`d = 2`, quadratic fields),
   - for any number field `K/Q` containing a primitive `M`-th root of unity
     `ζ : K` (`IsPrimitiveRoot ζ M`), `Nat.totient M ≤ Module.finrank ℚ K`.
3. Exact `X_1(N)` point-order extraction from `ZMod M × ZMod N` (`M ∣ N`):
   - `Nat.card (ZMod M × ZMod N) = M * N`,
   - `N` annihilates every element of `ZMod M × ZMod N`,
   - `(0, 1)` has exact additive order `N` (giving a point of exact order `N`).
4. Mazur's 15 torsion groups for `d = 1` (`Z/nZ` for `n ∈ {1..10, 12}` and
   `Z/2Z × Z/2mZ` for `m ∈ {1..4}`):
   - exact count `mazurPairs.card = 15`,
   - every `(M, N) ∈ mazurPairs` satisfies `M ∣ 2`, `M ∣ N`, and `M * N ≤ 16`,
   - sharpness `(2, 8) ∈ mazurPairs` with `2 * 8 = 16`,
   - exclusion `(1, 11) ∉ mazurPairs`.

What is not formalized: Merel's theorem itself (1996) or Mazur's theorem on
rational points of `X_1(N)`.

Credit: @yhay81
-/

namespace OMA.S_mo_374605

/-- The cyclic orders appearing in Mazur's theorem for `E_tors(Q)`. -/
def mazurCyclic : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}

/-- The `(M, N)` pairs `(Z/MZ × Z/NZ, M ∣ N)` in Mazur's list of 15 groups. -/
def mazurPairs : Finset (ℕ × ℕ) :=
  mazurCyclic.image (fun n ↦ (1, n)) ∪ {(2, 2), (2, 4), (2, 6), (2, 8)}

theorem main :
    (∀ (M N B : ℕ), 1 ≤ M → 1 ≤ N → M ∣ N →
      (M * N ≤ B → N ≤ B) ∧ (N ≤ B → M * N ≤ B ^ 2)) ∧
    (∀ (M : ℕ), 1 ≤ M →
      (Nat.totient M = 1 ↔ M = 1 ∨ M = 2) ∧
      (Nat.totient M ≤ 2 ↔ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6)) ∧
    (∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (ζ : K),
      1 ≤ M → IsPrimitiveRoot ζ M → Nat.totient M ≤ Module.finrank ℚ K) ∧
    (∀ (M N : ℕ), 1 ≤ M → 1 ≤ N → M ∣ N →
      Nat.card (ZMod M × ZMod N) = M * N ∧
      (∀ x : ZMod M × ZMod N, N • x = 0) ∧
      addOrderOf ((0 : ZMod M), (1 : ZMod N)) = N) ∧
    (mazurPairs.card = 15 ∧
      (∀ p ∈ mazurPairs, p.1 ∣ 2 ∧ p.1 ∣ p.2 ∧ p.1 * p.2 ≤ 16) ∧
      (2, 8) ∈ mazurPairs ∧ 2 * 8 = 16 ∧
      (1, 11) ∉ mazurPairs) := by
  sorry

end OMA.S_mo_374605
