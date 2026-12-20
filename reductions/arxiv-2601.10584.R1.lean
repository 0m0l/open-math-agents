import OMAStatements.S_arxiv_2601_10584

-- Credit: @dynamicwebpaige

/-!
# Classical Subclass and Extremal Split for Zalcman's Conjecture (arXiv:2601.10584)

Reduction of `OMA.S_arxiv_2601_10584.main` (Krushkal / Zalcman coefficient inequality
`‖a_n^2 - a_{2n-1}‖ ≤ (n - 1)^2` and rotated Koebe equality characterization for univalent
functions `f` in the class `S` on the unit disk and all `n ≥ 3`).

We split `f ∈ S` according to whether `f` lies in the union of the exact extremal family and
three canonical classical subclasses of `S`:
* Rotated Koebe functions `z / (1 - u * z)^2` (`‖u‖ = 1`), which achieve exact equality
  `‖a_n^2 - a_{2n-1}‖ = (n - 1)^2` for every `n ≥ 3`;
* Starlike functions of order `1/2` (`S*(1/2)`): `(z * f'(z) / f(z)).re > 1/2` on `disk \ {0}`;
* Convex univalent functions (`K`): `f'(z) ≠ 0` and `(1 + z * f''(z) / f'(z)).re > 0` on `disk`;
* Functions of bounded turning (`R`): `(f'(z)).re > 0` on `disk`.

Hypotheses:
* `H1`: Full Zalcman inequality and Koebe equality characterization on this resolved class.
* `H2`: Strict Zalcman inequality `‖a_n^2 - a_{2n-1}‖ < (n - 1)^2` on the complement of this class
  (the genuine open core, where Koebe equality is already excluded).
-/

namespace OMA.R_arxiv_2601_10584_R1

open OMA.S_arxiv_2601_10584 (disk coefficient)

/-- Zalcman inequality and Koebe equality characterization for rotated Koebe functions,
starlike functions of order `1/2`, convex univalent functions, and bounded-turning functions. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ((∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) ∨
      (∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) ∨
      (∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) ∨
      (∀ z ∈ disk, (0 : ℝ) < (deriv f z).re)) →
    ∀ n : ℕ, 3 ≤ n →
      let value := ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖
      let bound : ℝ := ((n : ℝ) - 1) ^ 2
      value ≤ bound ∧
        (value = bound →
          ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk)

/-- Strict Zalcman inequality for univalent functions in `S` outside the rotated Koebe family,
starlike functions of order `1/2`, convex univalent functions, and bounded-turning functions. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ¬ ((∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) ∨
      (∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) ∨
      (∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) ∨
      (∀ z ∈ disk, (0 : ℝ) < (deriv f z).re)) →
    ∀ n : ℕ, 3 ≤ n →
      ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ < ((n : ℝ) - 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_10584.main := by
  intro h1 h2 f hf hinj hf0 hdf0 n hn
  by_cases hcls :
      (∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) ∨
      (∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) ∨
      (∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) ∨
      (∀ z ∈ disk, (0 : ℝ) < (deriv f z).re)
  · exact h1 f hf hinj hf0 hdf0 hcls n hn
  · have hlt : ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ < ((n : ℝ) - 1) ^ 2 :=
      h2 f hf hinj hf0 hdf0 hcls n hn
    exact ⟨le_of_lt hlt, fun heq => absurd heq (ne_of_lt hlt)⟩

end OMA.R_arxiv_2601_10584_R1
