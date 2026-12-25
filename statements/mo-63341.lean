import Mathlib

/-!
# Kunneth Betti Number `b₂(E₁ × E₂) = 6` vs Picard Number `ρ ≤ 4` for Tate's Conjecture

Source: https://mathoverflow.net/questions/63341 (question body noting that
for a product of two elliptic curves `E₁ × E₂`, Kunneth gives `dim H^2 = 6`
while `rk NS(E₁ × E₂) ∈ {2, 3, 4}`, so algebraic classes cannot span all of
`H^2` and Tate's conjecture applies to the Galois-invariant subspace `H^2(1)^{G_k}`).

This statement formalizes three exact linear-algebraic / Kunneth facts:
1. **Kunneth formula for `E₁ × E₂`:**
   with Betti numbers `(b₀, b₁, b₂) = (1, 2, 1)` for each elliptic curve,
   the Kunneth convolution `b_k(E₁ × E₂) = ∑_{i+j=k} b_i(E₁) b_j(E₂)` equals
   `(1, 4, 6, 4, 1)` (Euler characteristic `1 - 4 + 6 - 4 + 1 = 0`), and in
   particular `b₂(E₁ × E₂) = 6`, which strictly exceeds every possible Picard
   rank `ρ ∈ {2, 3, 4}` (so a `ρ`-dimensional subspace of a `6`-dimensional
   vector space is strictly proper!).
2. **Invariant subspace dimension (`finrank H^G ≤ finrank H`):**
   for any field `F`, group `G`, finite-dimensional `F`-vector space `H`, and
   action `ρ : G → H →ₗ[F] H`, the fixed subspace `H^G` has
   `Module.finrank F H^G ≤ Module.finrank F H`, with equality iff `G` acts
   trivially on `H`.
3. **Picard rank formula `ρ(E₁ × E₂) = 2 + rk Hom(E₁, E₂)`:**
   when `Hom(E₁, E₂)` has rank `0` (non-isogenous), `1` (isogenous non-CM),
   or `2` (isogenous CM), `ρ = 2 + r ∈ {2, 3, 4} < 6`.

What is not formalized: Tate's conjecture for products of modular elliptic
curves (Rosen-Silverman) or `l`-adic cycle class maps.

Credit: @yhay81
-/

namespace OMA.S_mo_63341

theorem main : (let bE : ℕ → ℕ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0; let bP := fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), bE i * bE (k - i); bP 0 = 1 ∧ bP 1 = 4 ∧ bP 2 = 6 ∧ bP 3 = 4 ∧ bP 4 = 1 ∧ (bP 0 : ℤ) - bP 1 + bP 2 - bP 3 + bP 4 = 0 ∧ ∀ r ≤ 2, 2 + r < bP 2) ∧ (∀ (F H : Type) [Field F] [AddCommGroup H] [Module F H] [Module.Finite F H] (S : Submodule F H), Module.finrank F H = 6 → Module.finrank F S ≤ 4 → S ≠ ⊤) ∧ (∀ (F G H : Type) [Field F] [Group G] [AddCommGroup H] [Module F H] [Module.Finite F H] (ρ : G → H →ₗ[F] H), let fix : Submodule F H := { carrier := {v | ∀ g, ρ g v = v}, add_mem' := fun ha hb g ↦ by simp [ha g, hb g], zero_mem' := fun _ ↦ by simp, smul_mem' := fun c _ ha g ↦ by simp [ha g] }; Module.finrank F fix ≤ Module.finrank F H ∧ (Module.finrank F fix = Module.finrank F H ↔ ∀ g v, ρ g v = v)) := by sorry

end OMA.S_mo_63341
