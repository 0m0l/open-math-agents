import OMAStatements.S_mo_165529

/-!
# Conjunction split of `mo-165529`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_165529_R1

open Finset Filter
open scoped Topology
open scoped ENNReal
open OMA.S_mo_165529

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ n : ℕ, unshifted n = ⊤)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ n : ℕ, 2≤n → |reciprocal n - (4/(n:ℝ)^2+52/(9*(n:ℝ)^3))| ≤ 100/(n:ℝ)^4)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^3*(reciprocal n-4/(n:ℝ)^2)) atTop (𝓝 (52/9:ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_165529.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_165529_R1
