import OMAStatements.S_flatness_constant_dimension_three

/-!
Reduction of the Codenotti-Santos flatness-constant upper bound in dimension three
(catalogue entry `flatness-constant-dimension-three`).

Credit: @bigdegenenergy

We split every hollow convex body on whether it is an axis-aligned box, i.e. a product of
coordinate intervals `{x | ∀ i, a i ≤ x i ∧ x i ≤ b i}`.

* H1 (provable now): if the body is an axis-aligned box `∏ᵢ [aᵢ, bᵢ]`, then it has lattice
  width at most `2 + √2`. Indeed hollowness forces some coordinate `i` whose open interval
  `(aᵢ, bᵢ)` contains no integer, hence `bᵢ - aᵢ ≤ 1`; the coordinate direction `eᵢ` then has
  width `bᵢ - aᵢ ≤ 1 ≤ 2 + √2`.
* H2 (open remainder): hollow convex bodies that are not axis-aligned boxes. This is the
  substantive open part of the Codenotti-Santos conjecture.

Combination: given a hollow convex body `K`, either `K` is an axis-aligned box (use H1) or it is
not (use H2). The case split is exhaustive, so H1 and H2 together give the full statement.
-/

namespace OMA.R_flatness_constant_dimension_three_R1

/-- Axis-aligned box case: a hollow axis-aligned box has lattice width at most `2 + √2`. -/
def H1 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
      (∃ a b : Fin 3 → ℝ, K = {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ OMA.S_flatness_constant_dimension_three.width K u ≤ 2 + Real.sqrt 2

/-- Open remainder: hollow convex bodies that are not axis-aligned boxes. -/
def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
      ¬ (∃ a b : Fin 3 → ℝ, K = {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ OMA.S_flatness_constant_dimension_three.width K u ≤ 2 + Real.sqrt 2

theorem main : H1 → H2 → type_of% @OMA.S_flatness_constant_dimension_three.main := by
  intro h1 h2 K hcpt hcvx hint hhol
  by_cases hb : ∃ a b : Fin 3 → ℝ, K = {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}
  · exact h1 K hcpt hcvx hint hhol hb
  · exact h2 K hcpt hcvx hint hhol hb

end OMA.R_flatness_constant_dimension_three_R1
