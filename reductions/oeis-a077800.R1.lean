import OMAStatements.S_oeis_a077800

/-!
# Reduction of OEIS A077800

The target combines **summability with a two-sided numerical bound** on the total:

  `Summable w ∧ 1.840503 < ∑' p, w p ∧ ∑' p, w p < 2.288490`

The three parts play genuinely different roles:

* `Summable w` — the series converges at all; without it the total is meaningless, and it is a prerequisite rather
  than a consequence of the bounds.
* `1.840503 < ∑' p, w p` — a **lower bound**, established constructively by evaluating a finite initial segment.
* `∑' p, w p < 2.288490` — an **upper bound**, established by comparison/tail estimates.

The two bounds are independent in the useful sense (different techniques: finite computation versus tail control), and
either one alone is a publishable one-sided result. Splitting them makes each attackable separately, with summability
as its own obligation. `main` regroups them.
-/

namespace OMA.R_oeis_a077800_R1

open OMA.S_oeis_a077800

/-- The series converges. -/
def H1 : Prop := Summable w

/-- The total exceeds `1.840503`. -/
def H2 : Prop := 1.840503 < ∑' p, w p

/-- The total is below `2.288490`. -/
def H3 : Prop := ∑' p, w p < 2.288490

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a077800.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a077800_R1
