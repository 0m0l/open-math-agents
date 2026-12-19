import FormalConjectures.ErdosProblems.«655»

/-!
# Erdős Problem 655 (general position): an integer core with `c = 1/m`

The target asks for a real `c > 0` such that, for all large `n`, every valid `n`-point set in general
position determines at least `(1 + c) n / 2` distinct distances. `H2` is the integer core with `c = 1/m`:
a natural `m ≥ 1` with `(m + 1) n ≤ 2 m D` (all natural). `H1` is the bridge:
`(1 + 1/m) n / 2 = (m + 1) n / (2 m)`, so the natural inequality divided by `2 m` gives the real one.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos655_erdos_655_variants_general_position_R1

open Filter Asymptotics Finset EuclideanGeometry

/-- Bridge: the integer bound `(m + 1) n ≤ 2 m D` gives `(1 + 1/m) n / 2 ≤ D`. -/
def H1 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → Erdos655.IsValid X →
      InGeneralPosition X → (m + 1) * n ≤ 2 * m * distinctDistances X) →
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → Erdos655.IsValid X →
      InGeneralPosition X → (1 + c) * n / 2 ≤ distinctDistances X

/-- Integer core: some `m ≥ 1` with, eventually, `(m + 1) n ≤ 2 m D` for every admissible set. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ (X : Finset ℝ²), #X = n → Erdos655.IsValid X →
      InGeneralPosition X → (m + 1) * n ≤ 2 * m * distinctDistances X

theorem main : H1 → H2 → type_of% @Erdos655.erdos_655.variants.general_position := fun h1 h2 => h1 h2

end OMA.R_Erdos655_erdos_655_variants_general_position_R1
