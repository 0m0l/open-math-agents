import Mathlib

/-!
# Quasi-Unipotent Monodromy Operators: Invertibility, Root-of-Unity Eigenvalues, and Growth

Source: https://mathoverflow.net/q/73617 (question body recalling the
classical local monodromy theorem that the monodromy operator `T ∈ GL(V)` is
quasi-unipotent, and comparing it with the `p`-adic local monodromy theorem /
Crew's conjecture proved by André, Mebkhout, and Kedlaya).

This statement formalizes four exact linear-algebraic pillars of
quasi-unipotence `(T^m - 1)^n = 0` (`m ≥ 1`, `n ≥ 1`):

1. Explicit Neumann-series invertibility of `T^m` and `T`:
   in any ring `R`, if `N := T^m - 1` satisfies `N^n = 0` (`m ≥ 1`), then
   `T^m * ∑_{j=0}^{n-1} (-1)^j N^j = 1` and `(∑_{j=0}^{n-1} (-1)^j N^j) * T^m = 1`,
   hence both `T^m` and `T` are units (`IsUnit T`).
2. Root-of-unity eigenvalue theorem:
   over any field `K`, if `T : Module.End K V` satisfies `(T^m - 1)^n = 0` and
   `v ≠ 0` is an eigenvector with eigenvalue `λ` (`T v = λ • v`), then
   `λ ^ m = 1` (every eigenvalue is an `m`-th root of unity!).
3. Converse construction: if `T = ζ • (1 + N)` in a `K`-algebra where `ζ^m = 1`
   and `N^n = 0`, then `(T^m - 1)^n = 0` (so `T` is quasi-unipotent with the
   exact same index `m` and nilpotency bound `n`!).
4. Truncated binomial expansion of `T^{km}` for quasi-unipotent `T`:
   if `N := T^m - 1` satisfies `N^n = 0`, then for every `k : ℕ`,
   `T ^ (k * m) = ∑ j ∈ Finset.range n, (k.choose j : R) * N ^ j`
   (giving the exact polynomial-of-degree-`< n` growth of powers of `T^m`!).

What is not formalized: variations of Hodge structures, Robba rings, `(φ, Γ)`-modules,
or the `p`-adic local monodromy theorem (André-Mebkhout-Kedlaya).

Credit: @yhay81
-/

namespace OMA.S_mo_73617

theorem main :
    (∀ (R : Type) [Ring R] (T : R) (m n : ℕ), 1 ≤ m → (T ^ m - 1) ^ n = 0 →
      let N : R := T ^ m - 1
      let invTm : R := ∑ j ∈ Finset.range n, (-1 : R) ^ j * N ^ j
      T ^ m * invTm = 1 ∧ invTm * T ^ m = 1 ∧ IsUnit T) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
        (T : Module.End K V) (m n : ℕ) (lam : K) (v : V),
      v ≠ 0 → (T ^ m - 1) ^ n = 0 → T v = lam • v → lam ^ m = 1) ∧
    (∀ (K A : Type) [CommRing K] [Ring A] [Algebra K A]
        (ζ : K) (N : A) (m n : ℕ),
      ζ ^ m = 1 → N ^ n = 0 →
      ((ζ • (1 + N)) ^ m - 1) ^ n = 0) ∧
    (∀ (R : Type) [Ring R] (T : R) (m n k : ℕ),
      (T ^ m - 1) ^ n = 0 →
      T ^ (k * m) = ∑ j ∈ Finset.range n, (Nat.choose k j : R) * (T ^ m - 1) ^ j) := by
  sorry

end OMA.S_mo_73617
