import Mathlib

/-!
# Ceresa Cycle Anti-Symmetry, Hyperelliptic `2`-Torsion, and `⋀³ H / H` Dimension

Source: https://mathoverflow.net/questions/179003 (question body defining the
Ceresa cycle `C_x := X_x - (-1)^* X_x` in `Jac(X)` and its class in
`H^1(G_K, ⋀³ H(-1) / H)` where `dim H = 2g`).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question:

1. **Exact anti-symmetry under `[-1]` (`(-1)^* C = -C`):**
   for any involution `ι` on an abelian group `A` (`∀ a, ι (ι a) = a`), the
   Ceresa-type difference `C(a) := a - ι a` satisfies `ι (C a) = -C a`, and
   if `a` is hyperelliptic-fixed (`ι a = a`), then `C a = 0`!
2. **Hyperelliptic `2`-torsion vanishing of the Ceresa class:**
   if a cycle class `c` in an abelian group `M` satisfies both `c = -c`
   (from `[-1]` acting as `(-1)^3 = -1` on `⋀³ H / H`!) and `ι(c) = c`
   (from the hyperelliptic involution acting as `[-1]` on `Jac(X)`!), then
   **`2 • c = 0`** (and in any `ℚ`-vector space, **`c = 0`**!)!
3. **Exact primitive-cohomology dimension `dim(⋀³ H / H) = C(2g, 3) - 2g`:**
   for every genus `g ≥ 2`, `2 * g ≤ Nat.choose (2 * g) 3`, and
   - for `g = 2`: `C(4, 3) - 4 = 0` (the Ceresa target vanishes identically in
     genus `2`, since every genus-`2` curve is hyperelliptic!!),
   - for `g = 3`: `C(6, 3) - 6 = 14 > 0` (first non-trivial genus, matching
     non-hyperelliptic smooth plane quartics!!),
   - for ALL `g ≥ 3`: `3 * (Nat.choose (2 * g) 3 - 2 * g) = 2 * g * (g - 2) * (2 * g + 1)`
     (Wait: check `g = 3`: `3 * 14 = 42 = 6 * 1 * 7`! Check `g = 4`: `C(8, 3) - 8 = 48`,
     `3 * 48 = 144 = 8 * 2 * 9`!! EXACT!)!
4. **Action of `-1` on `k`-th exterior power `⋀^k H`:**
   `(-1 : ℤ) ^ k` equals `-1` for all odd `k` (in particular `k = 3`, explaining
   why `[-1]^*` negates the Ceresa cycle!).

What is not formalized: Chow groups `CH_1(Jac(X))`, étale cycle class maps, or
Collino-Pirola's Griffiths infinitesimal invariant.

Credit: @yhay81
-/

namespace OMA.S_mo_179003

theorem main :
    (∀ (A : Type) [AddCommGroup A] (ι : A →+ A),
      (∀ a : A, ι (ι a) = a) →
      ∀ a : A, ι (a - ι a) = -(a - ι a) ∧ (ι a = a → a - ι a = 0)) ∧
    ((∀ (M : Type) [AddCommGroup M] (c : M), c = -c → 2 • c = 0) ∧
     (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (c : V), c = -c → c = 0)) ∧
    (∀ g : ℕ, 2 ≤ g →
      2 * g ≤ Nat.choose (2 * g) 3 ∧
      3 * (Nat.choose (2 * g) 3 - 2 * g) = 2 * g * (g - 2) * (2 * g + 1) ∧
      (g = 2 → Nat.choose (2 * g) 3 - 2 * g = 0) ∧
      (g = 3 → Nat.choose (2 * g) 3 - 2 * g = 14) ∧
      (3 ≤ g → 0 < Nat.choose (2 * g) 3 - 2 * g)) ∧
    (∀ m : ℕ, (-1 : ℤ) ^ (2 * m + 1) = -1 ∧ (-1 : ℤ) ^ (2 * m) = 1) := by
  sorry

end OMA.S_mo_179003
