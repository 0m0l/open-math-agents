import Mathlib

/-!
# New Inner Models from Second Order Logics: Cardinal Arithmetic for `|P(κ) ∩ C^2(ω)| ≤ (κ^ω)^+`

Source: https://arxiv.org/abs/2508.17672
(Menachem Magidor and Jouko Vaananen, "New inner models from second order logics": the
cardinal-arithmetic inequalities underlying Theorem 1 (`|P(κ) ∩ C^2(ω)| ≤ (κ^ω)^+` for
`κ ≥ 2`) and its comparison with `|P(κ) ∩ C^*| ≤ (κ · ω₁)^+`.)

Conventions mapped to Mathlib:
- Cardinals live in `Cardinal.{0}`, with `ℵ₀ = Cardinal.aleph0`, `ℵ₁ = Cardinal.aleph 1`,
  `κ ^ ℵ₀ = κ^ω`, and `(κ^ω)^+ = Order.succ (κ ^ Cardinal.aleph0)`.
- We formalize the exact cardinal inequalities used in the proof of Theorem 1:
  for every cardinal `κ ≥ 2`,
  1. `ℵ₁ ≤ 2 ^ ℵ₀ ≤ κ ^ ℵ₀`,
  2. `ℵ₁ * κ ^ ℵ₀ = κ ^ ℵ₀` (bounding the union of an `ω₁`-chain of models of size `≤ κ^ω`),
  3. `(κ ^ ℵ₀) ^ ℵ₀ = κ ^ ℵ₀` (closure of size `κ^ω` under countable sequences),
  4. `κ * ℵ₁ ≤ κ ^ ℵ₀` and `(κ * ℵ₁)^+ ≤ (κ^ω)^+` (comparison with `C^*`),
  5. `ℵ₀ < cf(κ ^ ℵ₀)` (Konig's theorem) and `κ ^ ℵ₀ < (κ ^ ℵ₀)^+`.
- We also prove the chain-union bound: any family `M : α → Set X` indexed by `|α| ≤ ℵ₁`
  with each `|M i| ≤ κ ^ ℵ₀` has union `|⋃ i, M i| ≤ κ ^ ℵ₀`.

Not stated:
- Second-order logic `L^2(ω)`, the `J'_α` hierarchy defining `C^2(ω)`, Downward
  Lowenheim-Skolem for `L_{ω₁ω₁}`, transitive collapses, Woodin cardinals, and forcing
  absoluteness.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2508_17672

open Cardinal

def MainClaim : Prop :=
  (∀ κ : Cardinal.{0}, 2 ≤ κ →
    aleph 1 ≤ (2 : Cardinal.{0}) ^ aleph0 ∧
    (2 : Cardinal.{0}) ^ aleph0 ≤ κ ^ aleph0 ∧
    aleph 1 * κ ^ aleph0 = κ ^ aleph0 ∧
    (κ ^ aleph0) ^ aleph0 = κ ^ aleph0 ∧
    κ * aleph 1 ≤ κ ^ aleph0 ∧
    Order.succ (κ * aleph 1) ≤ Order.succ (κ ^ aleph0) ∧
    aleph0 < (κ ^ aleph0).ord.cof ∧
    κ ^ aleph0 < Order.succ (κ ^ aleph0)) ∧
  (∀ (κ : Cardinal.{0}) (X ι : Type) (M : ι → Set X),
    2 ≤ κ →
    #ι ≤ aleph 1 →
    (∀ i : ι, #(M i) ≤ κ ^ aleph0) →
    #(⋃ i : ι, M i) ≤ κ ^ aleph0)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2508_17672
