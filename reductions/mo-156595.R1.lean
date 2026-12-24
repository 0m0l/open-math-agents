import OMAStatements.S_mo_156595

/-!
# Conjunction split of `mo-156595`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_156595_R1

open Filter
open scoped Topology
open OMA.S_mo_156595

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ m t s : ℕ, 0 < m → TriRep m t s →
      |(TriCount t s : ℝ) - (Real.sqrt (2 * (m : ℝ))) ^ 3 / 6| ≤ 12 * (m : ℝ))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ T S : ℕ → ℕ, (∀ m, TriRep m (T m) (S m)) →
      Tendsto (fun m : ℕ => (TriCount (T m) (S m) : ℝ) / (Real.sqrt (2 * (m : ℝ))) ^ 3)
        atTop (𝓝 (1 / 6 : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_156595.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_156595_R1
