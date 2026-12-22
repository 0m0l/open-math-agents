import OMAStatements.S_arxiv_2410_16830

-- Credit: @dynamicwebpaige

/-!
# Reduction of Conjecture 1.3 on the diameter exponent of averaged random spanning trees

Reduction of `OMA.S_arxiv_2410_16830.main` (arXiv:2410.16830).

Unconditional results established here:
* Whenever `β` satisfies the sub-inverse-logarithmic decay condition
  `∀ δ > 0, ∀ᶠ n, β n ≤ δ * log n / n`, the supercritical hypothesis `abovePower β a`
  fails for every `a > 0` (since eventually `β n ≤ log n / n < 1 ≤ n ^ (a / 2)`).
* Consequently, for every nonnegative `β` satisfying this decay condition, both the
  intermediate-regime implication (`abovePower β (1 + γ)`) and the high-disorder
  implication (`abovePower β (4 / 3)`) hold vacuously.

The remaining hypotheses split `OMA.S_arxiv_2410_16830.main` along this decay condition:
* `H1`: for every nonnegative `β` with `β n = o(log n / n)`, the averaged random spanning
  tree diameter exponent is `1 / 2`.
* `H2`: the full three-regime conjecture for nonnegative `β` not satisfying
  `β n = o(log n / n)`.
-/

namespace OMA.R_arxiv_2410_16830_R1

open Filter MeasureTheory
open scoped BigOperators Topology Classical

/-- Uniform-spanning-tree perturbation regime: whenever `β n = o(log n / n)`, the diameter
exponent of the averaged random spanning tree on `K_n` is `1 / 2`. -/
def H1 : Prop :=
  let avgProb := fun (n : ℕ) (b : ℝ) (event : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter event, w ω T) / (∑ T ∈ trees, w ω T)
  ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ δ * Real.log (n : ℝ) / (n : ℝ)) →
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n : ℕ => avgProb n (β n) (fun T =>
        (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧ (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))
        Filter.atTop (nhds 1)

/-- Complementary regime: the full three-part conjecture for nonnegative `β` not satisfying
`β n = o(log n / n)`. -/
def H2 : Prop :=
  let avgProb := fun (n : ℕ) (b : ℝ) (event : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter event, w ω T) / (∑ T ∈ trees, w ω T)
  let diamExp := fun (β : ℕ → ℝ) (a : ℝ) =>
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n : ℕ => avgProb n (β n) (fun T =>
        (n : ℝ) ^ (a - ε) ≤ (T.diam : ℝ) ∧ (T.diam : ℝ) ≤ (n : ℝ) ^ (a + ε)))
        Filter.atTop (nhds 1)
  ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) →
    ¬ (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ δ * Real.log (n : ℝ) / (n : ℝ)) →
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ (n : ℝ) ^ ((1 : ℝ) + ε)) →
      diamExp β (1 / 2)) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 / 3 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ((1 + γ) - ε) ≤ β n) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ (n : ℝ) ^ ((1 + γ) + ε)) →
      diamExp β (1 / 2 - γ / 2)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ β n) →
      diamExp β (1 / 3))

/-- If `β n = o(log n / n)`, then `β` cannot satisfy the lower power bound `abovePower β a`
for any `a > 0`. -/
theorem not_abovePower_of_subLogInv {β : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hsub : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ δ * Real.log (n : ℝ) / (n : ℝ)) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (a - ε) ≤ β n) := by
  intro habove
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, β n ≤ 1 * Real.log (n : ℝ) / (n : ℝ) :=
    hsub 1 one_pos
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (a - a / 2) ≤ β n :=
    habove (a / 2) (half_pos ha)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n, hn1, hle, hge⟩ := (h3.and (h1.and h2)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog : Real.log (n : ℝ) < (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hdiv : 1 * Real.log (n : ℝ) / (n : ℝ) < 1 := by
    rw [one_mul, div_lt_one hn_pos]
    exact hlog
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (a - a / 2) := by
    apply Real.one_le_rpow hn_ge_one
    linarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_16830.main := by
  intro h1 h2 β hβ
  by_cases hsub :
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, β n ≤ δ * Real.log (n : ℝ) / (n : ℝ)
  · refine ⟨fun _ => ?_, fun γ hγ _ hab _ => ?_, fun hab => ?_⟩
    · exact h1 β hβ hsub
    · exact False.elim (not_abovePower_of_subLogInv (by linarith) hsub hab)
    · exact False.elim (not_abovePower_of_subLogInv (by norm_num) hsub hab)
  · exact h2 β hβ hsub

end OMA.R_arxiv_2410_16830_R1
