import Mathlib

/-!
# Distinct matched sums of two binary transversals

Source: https://math.stackexchange.com/questions/2060312 (the question)

Let `k` be a positive integer. Let `A = {a_1, …, a_{2^k}}` be a subset of `ℤ/2^{k+1}ℤ` whose
image in `ℤ/2^kℤ` is the whole `ℤ/2^kℤ`. Let `B = {b_1, …, b_{2^k}}` be a subset with the same
property. Is it always possible to find a permutation `σ` on `2^k` letters such that
`a_1 + b_{σ(1)}, …, a_{2^k} + b_{σ(2^k)}` are pairwise distinct?

Background given in the source: a weaker version of Snevily's conjecture, proved by Arsovski,
says that for odd `n` and `l < n` any two `l`-element subsets `A`, `B` of `ℤ/nℤ` admit such a
permutation; this fails for even `n`, and the question is the asker's guess for the
power-of-two case.

Conventions:
- The source asks a yes/no question (the asker calls it a gut feeling); `main` states the
  affirmative answer: such a permutation always exists.
- `k : ℕ` with `0 < k`, the source's positive integer.
- `A` and `B` are given as their enumerations `a b : Fin (2 ^ k) → ZMod (2 ^ (k + 1))`; the
  letters `1, …, 2^k` are `Fin (2 ^ k)` (indices `0, …, 2^k - 1`, a relabelling only).
- The image in `ℤ/2^kℤ` is taken with the canonical ring homomorphism
  `ZMod.castHom : ZMod (2 ^ (k + 1)) →+* ZMod (2 ^ k)` (reduction mod `2^k`, see `reduce`), and the
  hypothesis is that `i ↦ reduce k (a i)` is surjective. As `Fin (2 ^ k)` and `ZMod (2 ^ k)` both
  have `2^k` elements, this forces the `a_i` to be pairwise distinct, so `a` is exactly an
  enumeration of a `2^k`-element subset with full image, as in the source (same for `b`).
- A permutation on `2^k` letters is `Equiv.Perm (Fin (2 ^ k))`; the sums are taken in
  `ZMod (2 ^ (k + 1))`, and pairwise distinct means `i ↦ a i + b (σ i)` is injective.

Not stated here: the background (Snevily's conjecture for odd `n`, Arsovski's theorem), which is
context only.

Credit: @cenyejinxi
-/

namespace OMA.S_mse2060312_binary_transversal_sums

/-- The canonical ring homomorphism `ℤ/2^{k+1}ℤ → ℤ/2^kℤ` (reduction modulo `2^k`), coming from
the divisibility `2^k ∣ 2^{k+1}`. -/
abbrev reduce (k : ℕ) : ZMod (2 ^ (k + 1)) →+* ZMod (2 ^ k) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))

/-- For `k ≥ 1`, if `a, b : Fin (2^k) → ℤ/2^{k+1}ℤ` both reduce onto all of `ℤ/2^kℤ`, then some
permutation `σ` makes the sums `a i + b (σ i)` pairwise distinct. -/
theorem main : ∀ k : ℕ, 0 < k → ∀ a b : Fin (2 ^ k) → ZMod (2 ^ (k + 1)),
    Function.Surjective (fun i => reduce k (a i)) →
    Function.Surjective (fun i => reduce k (b i)) →
    ∃ σ : Equiv.Perm (Fin (2 ^ k)), Function.Injective (fun i => a i + b (σ i)) := by
  sorry

end OMA.S_mse2060312_binary_transversal_sums
