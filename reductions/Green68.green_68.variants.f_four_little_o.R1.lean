import FormalConjectures.GreensOpenProblems.«68»

/-!
# Green's problem 68 (`d = 4`, little-o form): an integer core over densities `1/k`

The target quantifies over real `ε > 0` with the real bound `f(p) ≤ ε p^3`. `H2` is the integer
core: for every `k ≥ 1`, eventually `k f(p) ≤ p^3` over primes `p`. `H1` is the bridge: given
`ε > 0`, pick `k` with `1/k < ε`; then `f(p) ≤ p^3 / k ≤ ε p^3`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green68_green_68_variants_f_four_little_o_R1

/-- Bridge: the integer density bounds for every `k` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3) →
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ ε * (p : ℝ) ^ 3

/-- Integer core: for every `k ≥ 1`, eventually `k f(p) ≤ p^3` over primes `p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.f_four_little_o := fun h1 h2 => h1 h2

end OMA.R_Green68_green_68_variants_f_four_little_o_R1
