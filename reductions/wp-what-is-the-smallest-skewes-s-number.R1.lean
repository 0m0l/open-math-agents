import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number

/-!
# Conjunction split of `wp-what-is-the-smallest-skewes-s-number`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_wp_what_is_the_smallest_skewes_s_number_R1

open intervalIntegral
open OMA.S_wp_what_is_the_smallest_skewes_s_number

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ y < skewesNumber, (Nat.primeCounting y : ℝ) ≤ li (y : ℝ))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (Nat.primeCounting skewesNumber : ℝ) > li (skewesNumber : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_what_is_the_smallest_skewes_s_number_R1
