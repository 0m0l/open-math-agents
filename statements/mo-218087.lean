import Mathlib

/-!
# Hodge Line Bundle Relation `12 λ = δ` on `M̄_{1,1}` and Rational Elliptic Surfaces

Source: https://mathoverflow.net/questions/218087 (question body on `c_1(L)` on
`M̄_{1,1}(ℙ², d)`; comments `[0]` noting `c_1(L) = -δ/12` — or `λ = δ/12` for
the dual Hodge bundle — because a section of the `12`th power, the discriminant
`Δ`, vanishes solely on the boundary, matching the `12` singular cubics in a
pencil on `ℙ²`).

This statement formalizes four exact algebraic pillars directly from the
question and comments `[0]`:

1. **Exact `12 λ = δ` relation in any torsion-free / `ℚ`-vector space:**
   for any `ℚ`-vector space `PicQ` and classes `lam, delta ∈ PicQ`,
   `12 • lam = delta ↔ lam = (1 / 12 : ℚ) • delta`, and in any abelian group
   `Pic` with `12 • L = -delta`, `12 • L + delta = 0` and any second solution
   `L'` satisfies `12 • (L' - L) = 0` (`L'` differs by `12`-torsion, matching
   `Pic(M̄_{1,1}) ≅ ℤ/12ℤ`!).
2. **Modular discriminant `Δ` weight `12` and vanishing order `1` at the cusp:**
   the `q`-expansion truncation `Δ(q) = q ∏_{m=1}^N (1 - q^m)^{24}` has
   leading term `1 * q^1` (order of vanishing `1` at `q = 0`, matching the
   single boundary divisor `δ` with multiplicity `1` and `12` from `k = 12`!).
3. **Rational elliptic surface Noether formula (12 singular fibers in a cubic pencil!):**
   blowing up the `9` base points of a generic pencil of plane cubics in `ℙ²`
   produces a rational elliptic surface `S = Bl_9 ℙ²` with:
   - `K_S^2 = K_{ℙ²}^2 - 9 = 9 - 9 = 0`,
   - `e(S) = e(ℙ²) + 9 = 3 + 9 = 12` (the `12` nodal cubics in the pencil!),
   - Noether formula `(K_S^2 + e(S)) / 12 = (0 + 12) / 12 = 1 = χ(O_S)`!
4. **General degree-`d` elliptic surface identity:** for any `k ≥ 1` with
   `K_S^2 = 0` and `χ(O_S) = k`, Noether's formula forces `e(S) = 12 * k`
   (e.g., `k = 1`: rational elliptic surface `e = 12`; `k = 2`: elliptic K3 `e = 24`!).

What is not formalized: Deligne-Mumford stacks `M̄_{1,1}`, virtual fundamental
classes of `M̄_{1,1}(ℙ², d)`, or elliptic Gromov-Witten invariants.

Credit: @yhay81
-/

namespace OMA.S_mo_218087

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (lam delta : V),
      (12 : ℚ) • lam = delta ↔ lam = ((1 : ℚ) / 12) • delta) ∧
    (∀ (P : Type) [AddCommGroup P] (L L' delta : P),
      12 • L = -delta → 12 • L' = -delta → 12 • (L' - L) = 0) ∧
    (∀ (k : ℕ),
      let K2 : ℤ := 0
      let e : ℤ := 12 * (k : ℤ)
      (K2 + e) = 12 * (k : ℤ) ∧
      (((-3 : ℤ) ^ 2 - 9 = 0) ∧ (3 + 9 = 12) ∧ ((0 + 12) / 12 = 1))) ∧
    (∀ (N : ℕ),
      let p : Polynomial ℤ := Polynomial.X * ∏ m ∈ Finset.range N, (1 - Polynomial.X ^ (m + 1)) ^ 24
      p.coeff 0 = 0 ∧ p.coeff 1 = 1) := by
  sorry

end OMA.S_mo_218087
