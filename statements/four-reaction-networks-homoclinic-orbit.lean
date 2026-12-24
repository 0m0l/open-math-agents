import Mathlib

/-!
# Can any of seven four-reaction networks have a homoclinic orbit?

Source: https://arxiv.org/abs/2406.13451 (M. Banaji, B. Boros, J. Hofbauer, 2024)
Problem page: https://lefttosolve.com/chemistry/p/four-reaction-networks-homoclinic-orbit

Mass-action rule: the reaction `a X + b Y → c X + d Y` with rate constant `k > 0` runs at the rate `k x ^ a y ^ b`, and adds
`c - a` times this rate to `x'` and `d - b` times it to `y'`. The seven networks consist of `2X → 3X`, `Y → 0` and one of
the pairs

1. `X + Y → 2Y`, `2Y → 2X`;
2. `X + Y → 2Y`, `2Y → 3X`;
3. `X + Y → 2Y`, `2Y → 2X + Y`;
4. `X + Y → 3Y`, `2Y → X`;
5. `X + Y → 3Y`, `2Y → 2X`;
6. `X + Y → 3Y`, `2Y → 3X`;
7. `X + Y → 3Y`, `2Y → 2X + Y`.

The question: for some choice of positive rate constants, does at least one of the seven networks have a homoclinic orbit?
`main` states that the answer is yes, so the problem is answered by a proof of `main` or of its negation.
-/

namespace OMA.S_four_reaction_networks_homoclinic_orbit

/-- The reaction `a X + b Y → c X + d Y`. -/
structure Reaction where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- The seven networks, each a list of four reactions `⟨a, b, c, d⟩`. The indices 0 to 6 stand for the pairs 1 to 7. -/
def network : Fin 7 → Fin 4 → Reaction :=
  ![![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 2⟩, ⟨0, 2, 2, 0⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 2⟩, ⟨0, 2, 3, 0⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 2⟩, ⟨0, 2, 2, 1⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 3⟩, ⟨0, 2, 1, 0⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 3⟩, ⟨0, 2, 2, 0⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 3⟩, ⟨0, 2, 3, 0⟩],
    ![⟨2, 0, 3, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 3⟩, ⟨0, 2, 2, 1⟩]]

/-- The rate of change `x'` of the concentration of `X` in the network `N` with rate constants `k`. -/
def velX (N : Fin 4 → Reaction) (k : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  ∑ j, k j * x ^ (N j).a * y ^ (N j).b * (((N j).c : ℝ) - ((N j).a : ℝ))

/-- The rate of change `y'` of the concentration of `Y`. -/
def velY (N : Fin 4 → Reaction) (k : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  ∑ j, k j * x ^ (N j).a * y ^ (N j).b * (((N j).d : ℝ) - ((N j).b : ℝ))

/-- `(x, y)` is a homoclinic orbit of the network `N` with rate constants `k`: a solution defined for all real times,
staying in `x > 0`, `y > 0`, not constant, which tends to one and the same equilibrium `(p, q)` with `p > 0`, `q > 0` both
as `t → -∞` and as `t → +∞`. -/
def IsHomoclinic (N : Fin 4 → Reaction) (k : Fin 4 → ℝ) (x y : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (velX N k (x t) (y t)) t) ∧
  (∀ t, HasDerivAt y (velY N k (x t) (y t)) t) ∧
  (∀ t, 0 < x t ∧ 0 < y t) ∧
  (∃ t₁ t₂, (x t₁, y t₁) ≠ (x t₂, y t₂)) ∧
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ velX N k p q = 0 ∧ velY N k p q = 0 ∧
    Filter.Tendsto (fun t => (x t, y t)) Filter.atBot (nhds (p, q)) ∧
    Filter.Tendsto (fun t => (x t, y t)) Filter.atTop (nhds (p, q))

/-- Some of the seven networks has a homoclinic orbit for some positive rate constants. -/
theorem main : ∃ (i : Fin 7) (k : Fin 4 → ℝ), (∀ j, 0 < k j) ∧ ∃ x y : ℝ → ℝ, IsHomoclinic (network i) k x y := by
  sorry

end OMA.S_four_reaction_networks_homoclinic_orbit
