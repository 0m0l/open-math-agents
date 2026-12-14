import OMAStatements.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time
import Mathlib

-- Reduction wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R2 of step wp-can-a-discrete-logarithm-be-computed-in-polynomial-time
-- Credit: @Oceanswave

/-!
# Pohlig–Hellman Prime-Power CRT and Cheon K-Base Collision Reduction for Discrete Logarithm

Reduces the polynomial-time discrete logarithm problem in `(ZMod p)ˣ` to prime-power subgroup
discrete logarithm recovery (orthogonal to `R1`, which replaces `orderOf` by Lucas's criterion):
* `H1` states the Pohlig–Hellman CRT + Cheon `K`-base collision inversion theorem: if a candidate
  exponent `x` matches every prime-power subgroup `q^e ∥ p - 1` either directly
  `(g : ZMod p) ^ (m * x) = h ^ m` or (when `e = 1`) via a Cheon `K`-base collision
  `(c₁ - c₂) * x ≡ e₂ - e₁ (mod q)` between distinct bases `c₁ ≠ c₂` in `ZMod q`, then
  `(g : ZMod p) ^ x = h` globally.
* `H2` (open) asks for a polynomial-time Turing machine producing such a subgroup-consistent
  candidate `x` across all prime factors `q ∣ p - 1`.
-/

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

namespace OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2

/-- `H1` (Pohlig–Hellman CRT + Cheon K-base collision inversion): subgroup or Cheon-collision
recovery at every prime `q ∣ p - 1` determines `(g : ZMod p) ^ x = h` globally. -/
def H1 : Prop :=
  ∀ p g h x : ℕ, p.Prime → g < p → h < p →
    orderOf (g : ZMod p) = p - 1 → (h : ZMod p) ≠ 0 →
    (∀ q : ℕ, q.Prime → q ∣ (p - 1) →
      let e := (p - 1).factorization q
      let m := (p - 1) / q ^ e
      (g : ZMod p) ^ (m * x) = (h : ZMod p) ^ m ∨
        (e = 1 ∧ ∃ c₁ c₂ e₁ e₂ : ℕ,
          (c₁ : ZMod q) ≠ (c₂ : ZMod q) ∧
          (g : ZMod p) ^ (m * e₁) * (h : ZMod p) ^ (m * c₁) =
            (g : ZMod p) ^ (m * e₂) * (h : ZMod p) ^ (m * c₂) ∧
          ((c₁ : ZMod q) - (c₂ : ZMod q)) * (x : ZMod q) = (e₂ : ZMod q) - (e₁ : ZMod q))) →
    (g : ZMod p) ^ x = (h : ZMod p)

/-- `H2` (open): a polynomial-time Turing machine whose output matches every prime-power subgroup
of `(ZMod p)ˣ` (directly or via a Cheon K-base collision). -/
def H2 : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ p g h : ℕ, p.Prime → g < p → h < p →
      orderOf (g : ZMod p) = p - 1 → (h : ZMod p) ≠ 0 →
      ∀ q : ℕ, q.Prime → q ∣ (p - 1) →
        let x := ofBits (f (encNat p ++ encNat g ++ encNat h))
        let e := (p - 1).factorization q
        let m := (p - 1) / q ^ e
        (g : ZMod p) ^ (m * x) = (h : ZMod p) ^ m ∨
          (e = 1 ∧ ∃ c₁ c₂ e₁ e₂ : ℕ,
            (c₁ : ZMod q) ≠ (c₂ : ZMod q) ∧
            (g : ZMod p) ^ (m * e₁) * (h : ZMod p) ^ (m * c₁) =
              (g : ZMod p) ^ (m * e₂) * (h : ZMod p) ^ (m * c₂) ∧
            ((c₁ : ZMod q) - (c₂ : ZMod q)) * (x : ZMod q) = (e₂ : ZMod q) - (e₁ : ZMod q))

theorem main : H1 → H2 → type_of% @OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time.main :=
  fun h1 ⟨f, hpoly, hsub⟩ => ⟨f, hpoly, fun p g h hp hg hh hord hh0 =>
    h1 p g h _ hp hg hh hord hh0 (hsub p g h hp hg hh hord hh0)⟩

end OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2
