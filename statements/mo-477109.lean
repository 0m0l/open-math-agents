import Mathlib

/-!
# Symmetric-Power and Rankin-Selberg `GL_n × GL_m` Automorphy Boundaries

Source: https://mathoverflow.net/questions/477109 (question body noting Kim's
automorphy of `Sym^4` vs Kim-Shahidi `Sym^9`, and Arthur's lift `Sp_4 → GL_4`;
comments `[6]` and `[1]` stating the Rankin-Selberg region `n, m ≥ 2 ∧ max n m ≥ 4`
vs the primitivity-known region `n, m ≤ 3 ∧ n * m ≤ 6`, highlighting
`Sym^2 f × Sym^2 g` on `GL_3 × GL_3`).

This statement formalizes four exact combinatorial/numerical theorems directly
from the question and comments `[6]` and `[1]`:

1. **Exact classification of the Rankin-Selberg region (`comment [1]`):**
   for integers `n, m ≥ 2`, the condition `n ≤ 3 ∧ m ≤ 3 ∧ n * m ≤ 6` holds
   **iff** `(n, m) ∈ {(2, 2), (2, 3), (3, 2)}`; its complement among `n, m ≥ 2`
   is **precisely** `max n m ≥ 4 ∨ (n = 3 ∧ m = 3)` (explaining why `GL_3 × GL_3`
   — such as `Sym^2 f × Sym^2 g` of degree `9`! — is the minimal case outside
   `nm ≤ 6` while `comment [6]` notes `max n m ≥ 4`!).
2. **Degree of `L(s, Sym^a f × Sym^b g)`:**
   for `GL_2` forms `f, g`, `deg(Sym^a f) = a + 1` and
   `deg(Sym^a f × Sym^b g) = (a + 1)(b + 1)`:
   - `Sym^4`: degree `5` (Kim), `Sym^9`: degree `10` (Kim-Shahidi),
   - `Sym^2 f × Sym^2 g`: degree `9` (`3 × 3`),
   - spin `L`-function of `Sp_4`: `2^2 = 4` (Arthur lift to `GL_4`).
3. **Exact Clebsch-Gordan decomposition degree check for `Sym^a × Sym^b`:**
   for all `a ≤ b`, `∑ k ∈ Finset.range (a + 1), (b + a - 2 * k + 1) = (a + 1) * (b + 1)`
   (checking dimension preservation of `Sym^a ⊗ Sym^b = ⨁_{k=0}^a Sym^{a+b-2k}` —
   e.g. `Sym^2 ⊗ Sym^2 = Sym^4 ⊕ Sym^2 ⊕ 1`, `9 = 5 + 3 + 1`!).
4. **Degree of `Sp_{2d}` spin `L`-function `2^d` vs standard `SO_{2d+1}` `2d`:**
   `2^1 = 2 = 2·1`, `2^2 = 4 = 2·2`, and for ALL `d ≥ 3`, `2 * d < 2 ^ d`
   (explaining why `Sp_4` spin lifts directly to `GL_4` while `Sp_6` spin has
   degree `8 > 6`!).

What is not formalized: automorphic representations of `GL_n`, Kim-Shahidi
functoriality, Arthur's classification for `GSp_4`, or Newton-Thorne's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_477109

theorem main :
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
      ((n ≤ 3 ∧ m ≤ 3 ∧ n * m ≤ 6) ↔
        (n = 2 ∧ m = 2) ∨ (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 2)) ∧
      (¬ (n ≤ 3 ∧ m ≤ 3 ∧ n * m ≤ 6) ↔ 4 ≤ max n m ∨ (n = 3 ∧ m = 3))) ∧
    (∀ a b : ℕ, a ≤ b →
      ∑ k ∈ Finset.range (a + 1), (b + a - 2 * k + 1) = (a + 1) * (b + 1)) ∧
    ((4 + 1 = 5) ∧ (9 + 1 = 10) ∧ ((2 + 1) * (2 + 1) = 9) ∧ (5 + 3 + 1 = 9)) ∧
    (∀ d : ℕ, (d = 1 ∨ d = 2 → 2 ^ d = 2 * d) ∧ (3 ≤ d → 2 * d < 2 ^ d)) := by
  sorry

end OMA.S_mo_477109
