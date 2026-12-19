import OMAReductions.R_erdos_589_R1
import Mathlib

/-!
# Reduction of the recorded-bounds step `erdos-589.R1.H2`

The step asks for the two bounds that the erdosproblems.com/589 source page records
for `g(n)`, the largest size of a no-three-on-a-line subset guaranteed inside any
`n`-point set of the plane with no four points on a line. Each hypothesis below is
one of the two published theorems recorded there, stated in the terms of the source
page:

* `H1` is Furedi's lower bound [Fu91b]: some `c > 0` satisfies
  `c * n^(1/2) * log n <= g(n)` for all sufficiently large `n`.
* `H2` is the Balogh-Solymosi upper bound [BaSo18]: for every `epsilon > 0`,
  `g(n) = O(n^(5/6 + epsilon))`.

`main` pairs the two inputs: the recorded-bounds step is exactly the conjunction of
the two published bounds, so the bridge adds no counting or asymptotic argument of
its own. The `g(n) = o(n)` part of the problem is the other step (`H1` there) and is
not touched here.
-/

namespace OMA.R_erdos_589_R1_H2_R1
open Filter Asymptotics OMA.S_erdos_589

/-- Furedi's lower bound for `g` [Fu91b]: some positive constant times
`n^(1/2) * log n` is eventually at most `g(n)`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt n * Real.log n ≤ (g n : ℝ)

/-- The Balogh-Solymosi upper bound for `g` [BaSo18]: for every positive `epsilon`,
`g(n)` is `O(n^(5/6 + epsilon))`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε))

theorem main : H1 → H2 → OMA.R_erdos_589_R1.H2 := fun h1 h2 => ⟨h1, h2⟩

end OMA.R_erdos_589_R1_H2_R1
