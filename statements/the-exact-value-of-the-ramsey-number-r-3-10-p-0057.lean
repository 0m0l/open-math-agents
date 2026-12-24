import Mathlib

/-!
# The exact value of the Ramsey number R(3,10)

Source: https://arxiv.org/abs/2401.00392
Credit: @SkylerIreland

The Ramsey number `R(s, t)` is the least `n` such that every simple graph on `n` vertices contains
a clique of size `s` or an independent set of size `t`. Exoo (1989) constructed a triangle-free
graph on 39 vertices with independence number 9, so `R(3,10) ≥ 40`; Angeltveit (arXiv:2401.00392)
proved `R(3,10) ≤ 41`. Hence `R(3,10) ∈ {40, 41}`. Problem: determine `R(3,10)`. Equivalently,
decide whether there exists a simple graph `G` on 40 vertices with no triangle (`ω(G) ≤ 2`) and
no independent set of size 10 (`α(G) ≤ 9`): if one exists, `R(3,10) = 41`; if none exists,
`R(3,10) = 40`.

The statement asserts that none exists, that is `R(3,10) = 40`, the value Angeltveit calls the
obvious conjecture. A disproof exhibits such a graph, proving `R(3,10) = 41`. An independent set
of size 10 in `G` is a 10-clique of its complement `Gᶜ`.
-/

namespace OMA.S_the_exact_value_of_the_ramsey_number_r_3_10_p_0057

/-- `G` has no triangle and no independent set of size `10`. -/
def IsThreeTenGraph {V : Type} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ Gᶜ.CliqueFree 10

theorem main : ¬ ∃ G : SimpleGraph (Fin 40), IsThreeTenGraph G := by
  sorry

end OMA.S_the_exact_value_of_the_ramsey_number_r_3_10_p_0057
