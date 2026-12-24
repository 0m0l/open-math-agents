import Mathlib

/-!
# Weyl Character Formula, Clebsch-Gordan Rule, and Quiver Euler Forms

Source: https://mathoverflow.net/q/26339 (question body noting that
Hirzebruch-Riemann-Roch for a flag variety of a finite-dimensional Lie algebra
is the Weyl character formula; comment `[0]` citing Kac's theorem and explicit
combinatorial identities for finite and affine ADE quivers).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[0]`:

1. `SL_2` Weyl character formula: for every `n : ℕ` and nonzero `t` in any
   field `K`,
   `(t - t⁻¹) * ∑ j ∈ Finset.range (n + 1), t ^ ((n : ℤ) - 2 * j) = t ^ (n + 1 : ℤ) - t ^ (-(n + 1 : ℤ))`.
2. `SL_2` Clebsch-Gordan product rule: for all `m n : ℕ` with `m ≤ n` and
   nonzero `t` in any field `K` (with `t^2 ≠ 1`),
   `χ_m(t) * χ_n(t) = ∑ k ∈ Finset.range (m + 1), χ_{n + m - 2k}(t)`.
3. `A_2` (`SL_3`) Weyl dimension formula: for all `a b : ℕ`,
   `2 ∣ (a + 1) * (b + 1) * (a + b + 2)`, matching `dim V(a, b) = (a + 1)(b + 1)(a + b + 2) / 2`.
4. Kac Euler/Tits quadratic form for finite `A_n` and affine `Ã_n` quivers:
   - for `A_n` (`n ≥ 1`), `q(v) = ∑ v_i^2 - ∑_{i=0}^{n-2} v_i v_{i+1}` satisfies
     `2 q(v) = v_0^2 + ∑_{i=0}^{n-2} (v_i - v_{i+1})^2 + v_{n-1}^2`, so `q(v) > 0`
     for every nonzero `v : Fin n → ℚ` (positive definite — finite type);
   - for affine `Ã_n` (`n ≥ 2`), `q_cyc(v) = ∑ v_i^2 - ∑_i v_i v_{i+1}` (indices mod `n`)
     satisfies `2 q_cyc(v) = ∑_i (v_i - v_{i+1})^2 ≥ 0`, vanishing iff `v` is constant
     (positive semidefinite — tame type, radical spanned by `(1, ..., 1)`).

What is not formalized: Nakajima quiver varieties, BGG category O, or Kac's
polynomial-count theorem over finite fields.

Credit: @yhay81
-/

namespace OMA.S_mo_26339

/-- `SL_2` Weyl character polynomial `χ_n(t) = ∑_{j=0}^n t^{n - 2j}`. -/
def sl2Char {K : Type} [Field K] (n : ℕ) (t : K) : K :=
  ∑ j ∈ Finset.range (n + 1), t ^ ((n : ℤ) - 2 * (j : ℤ))

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ) (t : K), t ≠ 0 →
      (t - t⁻¹) * sl2Char n t = t ^ ((n : ℤ) + 1) - t ^ (-((n : ℤ) + 1))) ∧
    (∀ (K : Type) [Field K] (m n : ℕ) (t : K), t ≠ 0 → t - t⁻¹ ≠ 0 → m ≤ n →
      sl2Char m t * sl2Char n t = ∑ k ∈ Finset.range (m + 1), sl2Char (n + m - 2 * k) t) ∧
    (∀ a b : ℕ, 2 ∣ (a + 1) * (b + 1) * (a + b + 2)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℚ),
      let q : ℚ := (∑ i : Fin n, v i ^ 2) -
        ∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩
      0 ≤ q ∧ (q = 0 ↔ v = 0)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℚ),
      let q : ℚ := (∑ i : Fin n, v i ^ 2) -
        ∑ i : Fin n, v i * v ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      0 ≤ q ∧ (q = 0 ↔ ∀ i j : Fin n, v i = v j)) := by
  sorry

end OMA.S_mo_26339
